/* V35 · Algorithm 1 Schedule Explorer (Eq. E.8, E.13, E.23). */
const PRESETS={
 cifar:{N:50000,b:128,E:100,sched:'cosine'},
 imagenet:{N:1280000,b:1024,E:90,sched:'cosine'},
 diffusion:{N:1280000,b:256,E:200,sched:'constant'},
 llm:{N:10000000,b:2048,E:1,sched:'cosine'}
};
const HORIZON_ROWS=[1,10,30,100,300];
const state={...PRESETS.cifar,preset:'cifar',variant:'risk',metric:'omb',betaFull:true};
const $=id=>document.getElementById(id);
const fmt=n=>n.toLocaleString('en-US');
const precision=n=>Number(n).toPrecision(6);
const betaText=b=>b.toFixed(Math.min(17,Math.max(6,Math.ceil(-Math.log10(Math.max(1-b,Number.EPSILON)))+3)));
const {computeOneMinusBetaInf,gammaForVariant,lrAtFraction,clockAt,gain,gainE4,constantMass,simulateAlg1Metrics}=window.EMA_SCHEDULE;

const SERIES=[
 {key:'alg',name:'Algorithm 1',color:'curve-0',width:3,dash:'solid'},
 {key:'e4',name:'Prop. E.4 floor',color:'curve-2',width:1.7,dash:'dot'},
 {key:'match',name:'Mass-matched β⋆',color:'curve-1',width:2,dash:'dash'},
 {key:'fixed999',name:'Fixed β = 0.999',color:'curve-3',width:1.4,dash:'dashdot'},
 {key:'fixed9999',name:'Fixed β = 0.9999',color:'curve-4',width:1.4,dash:'longdash'}
];
const visible=new Set(SERIES.map(x=>x.key));
let pending=null, current=null, cursor=0, renderedKey='', renderCount=0, plotBound=false, cursorFrame=0;
const color=name=>getComputedStyle(document.documentElement).getPropertyValue('--'+name).trim();
const limits={N:[5000,20000000],b:[32,4096],E:[1,300]};
function validConfig(N,b,E){return [N,b,E].every(Number.isSafeInteger)&&N>=limits.N[0]&&N<=limits.N[1]&&b>=limits.b[0]&&b<=Math.min(N,limits.b[1])&&E>=1&&E<=300;}
function syncUI(){
  $('in-logn').value=Math.log10(state.N);
  $('in-logb').value=Math.log2(state.b);
  $('in-epochs').value=state.E;
  $('exact-n').value=state.N;$('exact-b').value=state.b;$('exact-e').value=state.E;
  $('in-logn').setAttribute('aria-valuetext',fmt(state.N)+' samples');
  $('in-logb').setAttribute('aria-valuetext',fmt(state.b)+' samples per batch');
  $('in-epochs').setAttribute('aria-valuetext',state.E+' epochs');
  const steps=Math.ceil(state.N/state.b),last=state.N%state.b||state.b;
  const gamma=gammaForVariant(state.N,state.b,state.variant);
  $('config-steps').textContent=fmt(steps)+' updates / epoch';
  $('config-last').textContent=fmt(last)+' samples in final batch';
  $('config-total').textContent=fmt(steps*state.E)+' total updates';
  $('config-gamma').textContent=state.variant==='regret'?`Regret-Minimax · γ⋆ = ${precision(gamma)}`:'Risk-Minimax · γ = 1';
  $('batch-note').textContent=last===state.b?'Equal minibatches.':'Partial final batch retained; equal-minibatch RR assumptions do not hold.';
  for(const [attr,value] of [['sched',state.sched],['variant',state.variant],['metric',state.metric],['preset',state.preset]]){
    document.querySelectorAll(`[data-${attr}]`).forEach(el=>{const on=el.dataset[attr]===value;el.classList.toggle('is-active',on);el.setAttribute('aria-pressed',String(on));});
  }
}
function setPending(on){
  $('calc-status').textContent=on?'Updating…':'';
  $('results-region').setAttribute('aria-busy',String(on));
  $('btn-export-curve').disabled=on;
  $('btn-reset-chart').disabled=on||!window.Plotly;
  $('btn-beta-range').disabled=on;
  $('sample-index').disabled=on;
  $('sample-step').disabled=on;
  $('horizon-table-body').inert=on;
  $('plot-stage').classList.toggle('is-updating',on);
}
function scheduleRender(){
  syncUI();setPending(true);clearTimeout(pending);
  pending=setTimeout(()=>{pending=null;render();},160);
}
function flush(){clearTimeout(pending);pending=null;render();}
function sampleIndices(T,steps,sched,tCross){
  const sample=Array.from({length:321},(_,i)=>Math.round((T-1)*i/320));
  for(let i=0;i<=80;i++){
    const t=Math.round(Math.expm1(Math.log(T)*i/80));sample.push(t,T-1-t);
  }
  if(tCross>=0&&tCross<T)sample.push(Math.max(0,tCross-1),tCross,Math.min(T-1,tCross+1));
  if(sched==='step')for(let t=30*steps;t<T;t+=30*steps)sample.push(t-1,t);
  return [...new Set(sample.filter(t=>t>=0&&t<T))].sort((a,b)=>a-b);
}
function point(t,d){
  const clk=clockAt(t,d.clock);
  const h=gain(t,d.T,d.E,d.sched,d.N,d.b,d.variant,d.clock);
  const hE4=gainE4(t,d.T,d.E,d.sched,d.hInf,d.clock);
  return {t,epoch:t/d.stepsPerEp,lr:lrAtFraction(t/d.T,d.E,d.sched),n:clk.n,alg:h,e4:hE4,match:1-d.betaMatched,fixed999:.001,fixed9999:.0001};
}
function value(h,d){return state.metric==='omb'?h:state.metric==='beta'?1-h:1/h/d.stepsPerEp;}
function readout(t,updateMarker=true){
  if(!current)return;
  cursor=Math.max(0,Math.min(current.T-1,Math.round(t)));
  const p=point(cursor,current);
  $('sample-step').value=cursor;$('sample-step').max=current.T-1;
  $('sample-index').max=current.indices.length-1;
  let i=current.indices.findIndex(t=>t>=cursor);if(i<0)i=current.indices.length-1;
  if(i>0&&cursor-current.indices[i-1]<current.indices[i]-cursor)i--;
  $('sample-index').value=i;
  $('sample-epoch').textContent=`Epoch ${p.epoch.toFixed(5)} · update ${fmt(cursor+1)} of ${fmt(current.T)} · nₜ = ${precision(p.n)}`;
  $('sample-lr').textContent=precision(p.lr);
  $('sample-gain').textContent=precision(p.alg);
  $('sample-beta').textContent=betaText(1-p.alg);
  $('sample-window').textContent=precision(1/p.alg/current.stepsPerEp)+' ep';
  $('sample-match').textContent=state.metric==='beta'?betaText(current.betaMatched):precision(value(p.match,current));
  $('sample-match-label').textContent=state.metric==='omb'?'Matched gain':state.metric==='beta'?'Matched decay':'Matched window (ep)';
  $('sample-flag').textContent=cursor===0?'Initial copy step':cursor===current.tCross?'PR → √nₜ crossover':cursor===current.T-1?'Last executed update':'Exact update index';
  if(updateMarker&&plotBound&&window.Plotly){
    cancelAnimationFrame(cursorFrame);
    cursorFrame=requestAnimationFrame(()=>{const x=cursor/current.stepsPerEp;Plotly.relayout($('plot-stage'),{'shapes[0].x0':x,'shapes[0].x1':x});});
  }
}
function render(){
  cancelAnimationFrame(cursorFrame);syncUI();renderCount++;
  const {N,b,E,sched,variant}=state;
  const cur=simulateAlg1Metrics(N,b,E,sched,variant);
  const key=[N,b,E,sched,variant].join('/');
  const changed=key!==renderedKey;
  if(changed)cursor=cur.T-1;
  renderedKey=key;
  const variantTag=variant==='regret'?`γ⋆ = ${precision(cur.gamma)}`:'γ = 1';
  $('kpi-beta-inf').textContent=betaText(1-cur.ombInf);
  $('kpi-omb-inf').textContent=`Gain ${precision(cur.ombInf)} · q∞⁽²⁾ = ${precision(b/N)} · ${(1/cur.ombInf/cur.stepsPerEp).toFixed(3)} ep`;
  $('kpi-beta-opt').textContent=betaText(cur.optConstBeta);
  $('kpi-opt-win').textContent=`${cur.optWinEp.toPrecision(4)} ep nominal · ${cur.approximate?'approx. mass':'exact mass'}`;
  $('kpi-cross').textContent=cur.tCross>=cur.T?'Not reached':`${cur.epCross.toFixed(3)} ep`;
  $('kpi-cross-step').textContent=cur.tCross>=cur.T?`${variantTag} · needs nₜ ≥ ${cur.nCross.toFixed(1)}`:`t = ${fmt(cur.tCross)} · ${variantTag} · nₜ ≥ ${cur.nCross.toFixed(1)}`;
  $('kpi-beta-end').textContent=betaText(1-cur.endOmb);
  $('kpi-end-win').textContent=`Gain ${precision(cur.endOmb)} · ${precision(1/cur.endOmb/cur.stepsPerEp)} ep nominal`;
  $('mass-method').textContent=cur.approximate?'Approximate mass · midpoint blocks':'Exact mass · per-update recurrence';
  $('mass-value').textContent=precision(cur.q2);
  const indices=sampleIndices(cur.T,cur.stepsPerEp,sched,cur.tCross);
  current={N,b,E,sched,variant,gamma:cur.gamma,T:cur.T,stepsPerEp:cur.stepsPerEp,hInf:cur.ombInf,betaMatched:cur.optConstBeta,tCross:cur.tCross,approximate:cur.approximate,clock:cur.clock,indices,q2:cur.q2};
  window.emaCurveExport=current;
  const data=indices.map(t=>point(t,current));
  const xs=data.map(p=>p.epoch),steps=data.map(p=>p.t);
  const yTitle=state.metric==='omb'?'Gain 1 − βₜ (log)':state.metric==='beta'?'EMA decay βₜ':'Nominal window (epochs, log)';
  const yaxis={title:{text:yTitle,standoff:8,font:{size:12}},domain:[.29,1],gridcolor:color('border-subtle'),zeroline:false,automargin:true};
  if(state.metric!=='beta'){yaxis.type='log';yaxis.exponentformat='power';yaxis.showexponent='all';}
  else{
    const min=state.betaFull?0:Math.max(0,1-Math.max(.002,3*cur.ombInf,2*(1-cur.optConstBeta),2*cur.endOmb));
    yaxis.range=[min,1+(1-min)*.025];yaxis.tickformat=state.betaFull?'.2f':'.6f';
  }
  $('btn-beta-range').hidden=state.metric!=='beta';
  $('btn-beta-range').textContent=state.betaFull?'Focus near 1':'Show full range';
  $('plot-view-note').textContent=state.metric==='beta'?(state.betaFull?'Full decay range · includes t = 0 copy.':'Focused decay range · early values may be off-screen.'):(state.metric==='omb'?'Log gain · includes t = 0 copy.':'Nominal window · not the true mean age.');
  $('plot-horizon').textContent=`${E} epochs · ${fmt(cur.T)} updates · ${variant==='regret'?'Regret-Minimax':'Risk-Minimax'} · ${indices.length} plotted samples`;
  const traces=SERIES.map(c=>({uid:c.key,x:xs,y:data.map(p=>value(p[c.key],current)),customdata:steps,mode:'lines',name:c.name,visible:visible.has(c.key),line:{color:color(c.color),width:c.width,dash:c.dash,shape:'linear'},hovertemplate:'%{y:.8g}<extra>'+c.name+'</extra>'}));
  // Put the principal curve above the reference traces.
  traces.push(traces.shift());
  traces.push({uid:'lr',x:xs,y:data.map(p=>p.lr),customdata:steps,yaxis:'y2',mode:'lines',name:'Relative LR',line:{color:color('curve-4'),width:1.8,shape:sched==='step'?'hv':'linear'},hovertemplate:'%{y:.6g}<extra>Relative LR</extra>'});
  const plot=$('plot-stage');
  if(window.Plotly){
    const layout={shapes:[{type:'line',xref:'x',yref:'paper',x0:cursor/cur.stepsPerEp,x1:cursor/cur.stepsPerEp,y0:0,y1:1,line:{color:color('curve-4'),width:1,dash:'dot'},layer:'below'}],uirevision:key+':'+state.metric+':'+state.betaFull,hovermode:'x unified',showlegend:false,dragmode:'zoom',paper_bgcolor:'rgba(0,0,0,0)',plot_bgcolor:'rgba(0,0,0,0)',margin:{t:12,r:14,b:48,l:window.innerWidth<600?58:75},font:{family:'Inter, -apple-system, sans-serif',size:11,color:color('text-secondary')},xaxis:{title:{text:'Training progress (epochs)',font:{size:12}},anchor:'y2',gridcolor:color('border-subtle'),zeroline:false,hoverformat:'.5f',automargin:true,showspikes:true,spikemode:'across',spikethickness:1,spikecolor:color('curve-4')},yaxis,yaxis2:{domain:[0,.18],range:[0,1.05],title:{text:'LR / peak',font:{size:11},standoff:5},tickvals:[0,.5,1],gridcolor:color('border-subtle'),zeroline:false,automargin:true}};
    Plotly.react(plot,traces,layout,{responsive:true,displayModeBar:false,scrollZoom:false}).then(()=>{
      if(!plotBound){plotBound=true;plot.on('plotly_click',e=>{if(!pending&&e.points?.length)readout(e.points[0].customdata);});}
    }).catch(e=>{console.error('Plot rendering:',e);});
  }else {plot.textContent='Plotly unavailable; numerical readouts remain usable.';$('btn-reset-chart').disabled=true;}
  const tbody=$('horizon-table-body');tbody.replaceChildren();
  for(const h of [...new Set([...HORIZON_ROWS,E])].sort((a,b)=>a-b)){
    const m=simulateAlg1Metrics(N,b,h,sched,variant),tr=document.createElement('tr');
    tr.className=h===E?'is-current':'';
    tr.innerHTML=`<td><button type="button" class="horizon-btn" ${h===E?'aria-current="true"':''}>${h} ep${h===E?' · current':''}</button></td><td>${fmt(m.T)}</td><td>${betaText(m.optConstBeta)}</td><td>${betaText(1-m.endOmb)}</td><td>${precision(m.optWinEp)} ep</td><td>${precision(m.q2)}</td><td>${m.approximate?'Approx.':'Exact'}</td>`;
    tr.querySelector('button').addEventListener('click',()=>{state.E=h;state.preset='';flush();});
    tbody.append(tr);
  }
  readout(cursor,false);setPending(false);
}
for(const c of SERIES){
  const btn=document.createElement('button');btn.type='button';btn.className='series-toggle';btn.dataset.series=c.key;btn.setAttribute('aria-pressed','true');
  const swatch=document.createElementNS('http://www.w3.org/2000/svg','svg');swatch.setAttribute('viewBox','0 0 30 10');swatch.setAttribute('aria-hidden','true');
  const line=document.createElementNS(swatch.namespaceURI,'line');for(const [k,v] of Object.entries({x1:0,y1:5,x2:30,y2:5,stroke:color(c.color),'stroke-width':c.width,'stroke-dasharray':({solid:'',dash:'7 4',dot:'2 4',dashdot:'7 3 2 3',longdash:'12 4'})[c.dash]}))line.setAttribute(k,v);
  swatch.append(line);btn.append(swatch,document.createTextNode(c.name));$('series-legend').append(btn);
  btn.addEventListener('click',()=>{if(visible.has(c.key))visible.delete(c.key);else visible.add(c.key);btn.setAttribute('aria-pressed',String(visible.has(c.key)));flush();});
}
$('sample-index').addEventListener('input',e=>readout(current.indices[Number(e.target.value)]));
$('sample-step').addEventListener('change',e=>{const t=Number(e.target.value);readout(e.target.value!==''&&Number.isSafeInteger(t)?t:cursor);});
$('btn-reset-chart').addEventListener('click',()=>{
  const plot=$('plot-stage');if(!window.Plotly||!plot.layout)return;
  const min=state.betaFull?0:Math.max(0,1-Math.max(.002,3*current.hInf,2*(1-current.betaMatched)));
  Plotly.relayout(plot,{'xaxis.autorange':true,'yaxis.autorange':state.metric!=='beta',...(state.metric==='beta'?{'yaxis.range':[min,1+(1-min)*.025]}:{}),'yaxis2.range':[0,1.05]});
});
function buildCSV(d){
  const fields=['step_zero_based','epoch_at_step_start','dataset_size','batch_size','steps_per_epoch','total_steps','horizon_epochs','lr_schedule','alg1_variant','alg1_gamma','effective_clock_n','relative_lr','algorithm_gain','algorithm_beta','algorithm_nominal_window_epochs','prop_e4_gain','prop_e4_beta','mass_matched_gain','mass_matched_beta','mass_matched_nominal_window_epochs','fixed_999_beta','fixed_9999_beta','terminal_squared_weight_mass','mass_match_approximate','sampling'];
  return [fields.join(','),...d.indices.map(t=>{const p=point(t,d);return [t,p.epoch,d.N,d.b,d.stepsPerEp,d.T,d.E,d.sched,d.variant,d.gamma,p.n,p.lr,p.alg,1-p.alg,1/p.alg/d.stepsPerEp,p.e4,1-p.e4,p.match,d.betaMatched,1/p.match/d.stepsPerEp,.999,.9999,d.q2,d.approximate,'plot_sample'].join(',');})].join('\n')+'\n';
}
$('btn-export-curve').addEventListener('click',()=>{
  if(!current||pending)return;
  const url=URL.createObjectURL(new Blob([buildCSV(current)],{type:'text/csv;charset=utf-8'}));
  const a=document.createElement('a');a.href=url;a.download=`ema-alg1-${current.variant}-${current.sched}-${current.N}-${current.b}-${current.E}ep-sampled.csv`;a.click();setTimeout(()=>URL.revokeObjectURL(url),1000);
});
$('btn-beta-range').addEventListener('click',()=>{state.betaFull=!state.betaFull;flush();});
for(const key of ['sched','variant','metric'])document.querySelectorAll(`[data-${key}]`).forEach(btn=>btn.addEventListener('click',()=>{state[key]=btn.dataset[key];if(key==='sched')state.preset='';flush();}));
document.querySelectorAll('[data-preset]').forEach(btn=>btn.addEventListener('click',()=>{Object.assign(state,PRESETS[btn.dataset.preset],{preset:btn.dataset.preset});$('input-error').textContent='';flush();}));
for(const [id,key,convert] of [['in-logn','N',v=>Math.round(10**v)],['in-logb','b',v=>2**v],['in-epochs','E',v=>v]]){
  $(id).addEventListener('input',e=>{state[key]=Math.max(limits[key][0],Math.min(limits[key][1],convert(Number(e.target.value))));state.preset='';$('input-error').textContent='';scheduleRender();});
  $(id).addEventListener('change',()=>{if(pending)flush();});
}
for(const [id,key] of [['exact-n','N'],['exact-b','b'],['exact-e','E']]){
  $(id).addEventListener('change',e=>{
    const v=Number(e.target.value),next={...state,[key]:v};
    if(!validConfig(next.N,next.b,next.E)){$('input-error').textContent=`Enter a whole number within ${fmt(limits[key][0])}–${fmt(limits[key][1])}. Previous value retained.`;syncUI();return;}
    state[key]=v;state.preset='';$('input-error').textContent='';flush();
  });
}
render();
