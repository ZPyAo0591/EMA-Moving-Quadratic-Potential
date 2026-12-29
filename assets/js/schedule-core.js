/* V34: DOM-independent V33 numerical kernel, unchanged. */
window.EMA_SCHEDULE = (() => {
function computeOneMinusBetaInf(N, b) {
  const term = Math.sqrt(1 - 1 / N) + Math.sqrt(Math.log(Math.E + N / b));
  return (2 * b) / (N * term * term + b);
}

function lrAtFraction(frac, totalEp, sched) {
  if (sched === 'constant') return 1;
  if (sched === 'step') return Math.pow(0.1, Math.floor(frac * totalEp / 30 + 1e-12));
  // Positive cosine at every executed update t=0,...,T-1.
  return Math.pow(Math.cos(Math.PI * frac / 2), 2);
}
function gain(t, T, E, sched, hInf) {
  if(t===0)return 1;
  return Math.min(1, hInf / (-Math.expm1((t+1)*Math.log1p(-hInf))) *
    Math.sqrt(lrAtFraction(t/T,E,sched)));
}
function constantMass(beta,T) {
  if (beta === 0) return 1;
  return (1-beta)/(1+beta)*(-Math.expm1(2*T*Math.log(beta)));
}
const cache = new Map();
function simulateAlg1Metrics(N,b,E,sched) {
  const key=[N,b,E,sched].join('/');
  if(cache.has(key)) return cache.get(key);
  const stepsPerEp=Math.max(1,Math.ceil(N/b)), T=E*stepsPerEp;
  const ombInf=computeOneMinusBetaInf(N,b);
  let q2=1;
  // Exact first update. Large horizons use piecewise-constant midpoint blocks.
  const approximate=T>250000 && sched!=='constant';
  const stride=approximate?Math.ceil((T-1)/16000):1;
  if(sched==='constant') {
    const z=T*Math.log1p(-ombInf);
    q2=ombInf/(2-ombInf)*(1+Math.exp(z))/(-Math.expm1(z));
  } else for(let t=1;t<T;){
    let n=Math.min(stride,T-t);
    if(sched==='step') {
      const next=(Math.floor(t/(30*stepsPerEp))+1)*30*stepsPerEp;
      n=Math.min(n,Math.max(1,next-t));
    }
    const h=gain(t+(n-1)/2,T,E,sched,ombInf);
    const z=2*n*Math.log1p(-h), decay=Math.exp(z);
    q2=q2*decay+h/(2-h)*(-Math.expm1(z));
    t+=n;
  }
  let lo=0,hi=1;
  for(let i=0;i<55;i++){
    const mid=(lo+hi)/2;
    if(constantMass(mid,T)>q2) lo=mid; else hi=mid;
  }
  const optConstBeta=q2>=1?0:(lo+hi)/2;
  const endOmb=gain(T-1,T,E,sched,ombInf);
  const result={T,stepsPerEp,ombInf,q2,optConstBeta,
    optWinEp:1/(1-optConstBeta)/stepsPerEp,endOmb,approximate,
    regime:sched==='constant'?'Constant LR':sched==='step'?'Step scaling':'Cosine scaling',
    regimeCls:sched==='constant'?'is-ceiling':'is-freeze'};
  if(cache.size>80) cache.clear();
  cache.set(key,result); return result;
}


return {computeOneMinusBetaInf,lrAtFraction,gain,constantMass,simulateAlg1Metrics};
})();
