/* ============================================================================
   EMA Theory Roadmap — Public Showcase Edition (30 Clean Results)
   Stage I (App. A) | Stage II (App. B) | Stage III-A (App. C) & III-B (App. D)
   Stage IV (App. E: Prop. E.1, E.2, E.3 & Alg. 1) | Stage V (App. F: Lem. F.1–F.11)
   Orthogonal proof routes and separate core/all-result reading views.
   ============================================================================ */

const SVG_NS = 'http://www.w3.org/2000/svg';
const WORLD_W = 1790;
const WORLD_H = 950;

function tex(str, displayMode = false) {
  if (typeof window.renderTexString === 'function') {
    return window.renderTexString(str, displayMode);
  }
  return str || '';
}

const {LANES,NODES,GRAPH_EDGES,PARENTS,CHILDREN,EDGE_ROUTES}=window.EMA_ROADMAP;

const stagePan = document.getElementById('stage-pan');
const stageWorld = document.getElementById('stage-world');
const SUPPORTS_CSS_ZOOM = typeof CSS !== 'undefined' && CSS.supports && CSS.supports('zoom', '1.5');
const lanesLayer = document.getElementById('lanes-layer');
const edgesLayer = document.getElementById('edges-layer');
const nodesLayer = document.getElementById('nodes-layer');
const canvasPane = document.getElementById('canvas-pane');
const zoomReadout = document.getElementById('zoom-readout');
const workspaceEl = document.getElementById('workspace');
const inspectorEl = document.getElementById('inspector-pane');

function readHash(){try{return decodeURIComponent(location.hash.slice(1));}catch(_){return '';}}
const initialId = readHash();
let selectedId = Object.hasOwn(NODES,initialId) ? initialId : 'ALG1';
let traceMode = 'all';
let hasInspected = Boolean(initialId);
let viewMode = 'all';
let coreScope=false;
let suppressClickUntil=0;
const selectionHistory=[selectedId];
let historyIndex=0;
const miniNodes={};
const reducedMotion=matchMedia('(prefers-reduced-motion: reduce)');
function reachable(id, graph) {
  const seen=new Set(), stack=[...graph[id]];
  while(stack.length){const v=stack.pop();if(seen.has(v))continue;seen.add(v);stack.push(...graph[v]);}
  return seen;
}
let activeFilter = 'all';
const nodeEls = {};
const edgeEls = [];

function createSvg(tag, attrs = {}) {
  const el = document.createElementNS(SVG_NS, tag);
  Object.entries(attrs).forEach(([k, v]) => el.setAttribute(k, v));
  return el;
}

function buildEdgePath(e) {
  return EDGE_ROUTES[`${e.from}:${e.to}`];
}
function initMinimap(){
  const lanes=document.getElementById('mini-lanes'), nodes=document.getElementById('mini-nodes');
  lanes.replaceChildren();nodes.replaceChildren();
  LANES.forEach(l=>lanes.appendChild(createSvg('rect',{x:l.x,y:l.y,width:l.w,height:l.h,rx:14,fill:'#fff',stroke:'#d2dce7','stroke-width':5})));
  Object.values(NODES).forEach(n=>{
    const rect=createSvg('rect',{x:n.x,y:n.y,width:n.w,height:n.h,rx:9,fill:`var(--${n.kind==='aux'?'aux':n.pillar}-edge)`,class:'map-node'});
    nodes.appendChild(rect);miniNodes[n.id]=rect;
  });
}
function shortLabel(n){
  return n.id==='E3'?tex('Finite-time mass, forgetting & lag'):tex(n.shortDesc);
}
function initDiagram() {
  lanesLayer.innerHTML = '';
  LANES.forEach(l => {
    const div = document.createElement('div');
    div.className = `lane-box ${l.cls || ''}`;
    div.style.left = `${l.x}px`;
    div.style.top = `${l.y}px`;
    div.style.width = `${l.w}px`;
    div.style.height = `${l.h}px`;
    div.innerHTML = `<div class="lane-title">${tex(l.title)}</div><div class="lane-sub">${tex(l.sub)}</div>`;
    lanesLayer.appendChild(div);
  });

  edgesLayer.innerHTML = '';
  edgeEls.length = 0;
  GRAPH_EDGES.forEach(e => {
    const tone = e.kind === 'main' ? NODES[e.to].pillar : 'trunk';
    e._tone = tone;
    const path = createSvg('path', {
      d: buildEdgePath(e),
      class: `edge-path edge-${tone}${e.extra?' extra-edge':''}${NODES[e.from].kind==='aux'||NODES[e.to].kind==='aux'?' aux-edge':''}`,
      'marker-end': `url(#arrow-${tone})`
    });
    edgesLayer.appendChild(path);
    edgeEls.push({ edge: e, el: path });
  });

  nodesLayer.innerHTML = '';
  Object.values(NODES).forEach(n => {
    const card = document.createElement('div');
    card.className = `node-card kind-${n.kind} pillar-${n.pillar}`;
    card.dataset.id = n.id;
    card.tabIndex = 0;
    card.setAttribute('role','button');
    card.setAttribute('aria-label',`${n.name}: ${n.shortDesc}`);
    card.addEventListener('keydown', ev => {
      if (ev.key === 'Enter' || ev.key === ' ') { ev.preventDefault(); selectNode(n.id); }
    });
    card.style.left = `${n.x}px`;
    card.style.top = `${n.y}px`;
    card.style.width = `${n.w}px`;
    card.style.height = `${n.h}px`;
    card.innerHTML = `
      <div class="node-name">${n.name}</div>
      <div class="node-short">${shortLabel(n)}</div>
      <div class="node-math">${tex(n.math)}</div>
    `;
    card.addEventListener('focus',()=>revealNode(n.id));
    card.addEventListener('click', ev => {
      ev.stopPropagation();
      if(performance.now()<suppressClickUntil)return;
      selectNode(n.id);
    });
    nodesLayer.appendChild(card);
    nodeEls[n.id] = card;
  });
}

const CORE_IDS = new Set(['A1', 'A2', 'A3', 'A4', 'A5', 'B1', 'B2', 'B3', 'B4', 'F1', 'F2', 'F3']);
const FUNC_BRANCH_IDS = new Set(['A1', 'A2', 'A4', 'B1', 'B2', 'B4', 'C1', 'C2', 'C3', 'E1', 'E3', 'ALG1', 'F1', 'F2', 'F3', 'F5', 'F6']);
const STAB_BRANCH_IDS = new Set(['A1', 'A2', 'A4', 'A5', 'B1', 'B2', 'B3', 'B4', 'D1', 'D2', 'D3', 'E2', 'E3', 'ALG1', 'F4', 'F7', 'F8', 'F9', 'F10', 'F11']);

function matchesFilter(node) {
  if (activeFilter === 'all') return true;
  if (activeFilter === 'main') return node.kind === 'main';
  if (activeFilter === 'opt') return CORE_IDS.has(node.id);
  if (activeFilter === 'func') return FUNC_BRANCH_IDS.has(node.id);
  if (activeFilter === 'stab') return STAB_BRANCH_IDS.has(node.id);
  return true;
}

const resultPicker = document.getElementById('result-picker');
const resultSearch = document.getElementById('result-search');
function normalizeSearch(v){return v.toLowerCase().replace(/[^a-z0-9]/g,'');}
function updatePicker(query=''){
  const q=normalizeSearch(query);
  const list=Object.values(NODES).filter(n=>!q||[n.id,n.name,n.shortDesc].some(v=>normalizeSearch(v).includes(q)));
  resultPicker.replaceChildren();
  for(const n of list){const o=document.createElement('option');o.value=n.id;o.textContent=n.name;resultPicker.append(o);}
  if(!list.length){const o=document.createElement('option');o.textContent='No matching results';o.value='';resultPicker.append(o);}
  resultPicker.disabled=!list.length;
  if(list.some(n=>n.id===selectedId))resultPicker.value=selectedId;
  document.getElementById('search-status').textContent=`${list.length} matching results`;
  return list;
}
function jumpTo(id){if(!Object.hasOwn(NODES,id))return;selectNode(id);requestAnimationFrame(()=>focusNode(id));}
resultSearch.addEventListener('input',()=>updatePicker(resultSearch.value));
resultSearch.addEventListener('keydown',e=>{
  if(e.key==='Enter'){e.preventDefault();jumpTo(resultPicker.value);}
  if(e.key==='Escape'){resultSearch.value='';updatePicker();resultSearch.blur();}
});
document.getElementById('search-go').addEventListener('click',()=>jumpTo(resultPicker.value));
updatePicker();
function syncViewButtons(){
  canvasPane.classList.toggle('is-core-view',coreScope);
  for(const [id,mode] of [['btn-core','core'],['btn-fit','all'],['btn-focus','focus']]) document.getElementById(id).setAttribute('aria-pressed',String(viewMode===mode));
}
function visibleArea(){const r=canvasPane.getBoundingClientRect();return {width:r.width,height:window.innerWidth<=860?Math.max(48,r.height-(inspectorEl.classList.contains('is-sheet-open')?inspectorEl.offsetHeight:42)):r.height};}
function focusNode(id,animate=true) {
  if(NODES[id].kind==='aux')coreScope=false;
  viewMode='focus';syncViewButtons();
  const n=NODES[id], rect=visibleArea();
  const visibleH=rect.height;
  const z=Math.min(1.25,(rect.width-32)/n.w,Math.max(.08,(visibleH-20)/n.h));
  moveCamera(rect.width/2-(n.x+n.w/2)*z,visibleH/2-(n.y+n.h/2)*z,z,animate);
}
resultPicker.addEventListener('change',()=>jumpTo(resultPicker.value));
function selectNode(id, record=true) {
  if (!Object.hasOwn(NODES,id)) return;
  if(record && id!==selectedId){
    selectionHistory.splice(historyIndex+1);
    selectionHistory.push(id);historyIndex=selectionHistory.length-1;
  }
  const changed=id!==selectedId;
  if(coreScope&&NODES[id].kind==='aux'){coreScope=false;viewMode='custom';syncViewButtons();}
  hasInspected=true;
  selectedId=id;
  if(![...resultPicker.options].some(o=>o.value===id)){resultSearch.value='';updatePicker();}
  if(window.innerWidth>860 && workspaceEl.classList.contains('is-sidebar-hidden')) {
    togglePanel(false,id);
  }
  renderState();
  if(changed)document.getElementById('panel-node').scrollTop=0;
  if(window.innerWidth<=860){inspectorEl.classList.add('is-sheet-open');syncSheet();focusNode(id);}
}
function moveHistory(delta){
  const next=historyIndex+delta;
  if(next<0||next>=selectionHistory.length)return;
  historyIndex=next;selectNode(selectionHistory[next],false);focusNode(selectedId);
}
document.getElementById('history-back').addEventListener('click',()=>moveHistory(-1));
document.getElementById('history-forward').addEventListener('click',()=>moveHistory(1));
document.getElementById('trace-mode').addEventListener('change',e=>{traceMode=e.target.value;hasInspected=true;if(coreScope&&traceMode!=='all'){fitToView(true,'all');}renderState();});
document.getElementById('copy-result').addEventListener('click',async e=>{
  const btn=e.currentTarget,url=new URL(location.href);url.hash=selectedId;
  try{await navigator.clipboard.writeText(url.href);btn.textContent='Copied';}
  catch(_){const field=document.createElement('textarea');field.value=url.href;document.body.append(field);field.select();let ok=false;try{ok=document.execCommand('copy')}catch(_){}field.remove();btn.textContent=ok?'Copied':'Copy failed';}
  setTimeout(()=>btn.textContent='Copy link',1600);
});

function renderDepChips(containerId, ids) {
  const box = document.getElementById(containerId);
  box.innerHTML = '';
  const list = Array.from(ids);
  if (!list.length) {
    box.innerHTML = `<span class="dep-empty">${containerId==='detail-parents'?'No recorded prerequisites':'No recorded dependents'}</span>`;
    return;
  }
  list.forEach(id => {
    const n = NODES[id];
    if (!n) return;
    const btn = document.createElement('button');
    btn.type = 'button';
    btn.className = 'dep-chip';
    btn.style.setProperty('--chip-edge',`var(--${n.pillar}-edge)`);
    btn.textContent = n.name;
    btn.addEventListener('click', () => { selectNode(id); if(window.innerWidth>860)revealNode(id); });
    box.appendChild(btn);
  });
}

function revealNode(id) {
  const n=NODES[id],rect=visibleArea(),pad=12;
  const x=panX+n.x*zoom,y=panY+n.y*zoom,w=n.w*zoom,h=n.h*zoom;
  if(w>rect.width-pad*2||h>rect.height-pad*2){focusNode(id);return;}
  const dx=x<pad?pad-x:x+w>rect.width-pad?rect.width-pad-x-w:0;
  const dy=y<pad?pad-y:y+h>rect.height-pad?rect.height-pad-y-h:0;
  if(dx||dy){viewMode='custom';syncViewButtons();moveCamera(panX+dx,panY+dy,zoom);}

}
function renderState() {
  const sel = NODES[selectedId];
  if([...resultPicker.options].some(o=>o.value===selectedId))resultPicker.value=selectedId;
  document.querySelectorAll('[data-filter]').forEach(btn=>{btn.setAttribute('aria-pressed',String(traceMode==='all'&&btn.dataset.filter===activeFilter));btn.classList.toggle('is-active',traceMode==='all'&&btn.dataset.filter===activeFilter);});
  const neighbors = new Set([...PARENTS[selectedId], ...CHILDREN[selectedId]]);
  const upstream=reachable(selectedId,PARENTS), downstream=reachable(selectedId,CHILDREN);
  const related=traceMode==='up'?upstream:traceMode==='down'?downstream:neighbors;
  const traced=new Set([selectedId,...related]);
  document.getElementById('history-back').disabled=historyIndex===0;
  document.getElementById('history-forward').disabled=historyIndex===selectionHistory.length-1;
  document.getElementById('trace-status').textContent=traceMode==='all'
    ? `${PARENTS[selectedId].size} direct prerequisites · ${CHILDREN[selectedId].size} direct dependents`
    : `${related.size} ${traceMode==='up'?'upstream':traceMode==='down'?'downstream':'directly related'} results · dashed lines show additional recorded links`;
  inspectorEl.style.setProperty('--detail-edge',`var(--${sel.kind==='aux'?'aux':sel.pillar}-edge)`);

  Object.values(NODES).forEach(n => {
    const el = nodeEls[n.id];
    const inFilter = n.id===selectedId || (traceMode==='all'?matchesFilter(n):traced.has(n.id));
    el.classList.toggle('is-selected', n.id === selectedId);
    el.setAttribute('aria-pressed',String(n.id === selectedId));
    el.classList.toggle('is-neighbor', hasInspected && related.has(n.id));
    el.classList.toggle('is-dimmed', !inFilter);
    miniNodes[n.id]?.classList.toggle('is-dimmed',!inFilter);
    miniNodes[n.id]?.classList.toggle('is-selected',n.id===selectedId);
  });

  edgeEls.forEach(({ edge, el }) => {
    const direct=hasInspected && (edge.from===selectedId||edge.to===selectedId);
    const connected=traceMode==='all'?direct:traceMode==='direct'?direct:traced.has(edge.from)&&traced.has(edge.to);
    const bothIn=traceMode==='all'?matchesFilter(NODES[edge.from])&&matchesFilter(NODES[edge.to]):connected;
    el.classList.toggle('is-highlight', connected);
    el.classList.toggle('is-dimmed', !connected && !bothIn);
    el.setAttribute('marker-end', connected ? 'url(#arrow-highlight)' : `url(#arrow-${edge._tone})`);
    if(connected)edgesLayer.appendChild(el);
  });

  const badgeEl = document.getElementById('detail-badge');
  badgeEl.textContent = sel.badge;
  badgeEl.className = `role-badge pillar-${sel.kind==='aux'?'aux':sel.pillar}`;
  document.getElementById('detail-stage').textContent = sel.stage;
  document.getElementById('detail-title').textContent = sel.name;
  document.getElementById('detail-subtitle').innerHTML = shortLabel(sel);
  document.getElementById('detail-formula').innerHTML = tex(sel.formula, true);
  document.getElementById('detail-desc').innerHTML = tex(sel.desc);
  document.getElementById('sheet-handle-label').textContent = `${sel.name} · Tap to toggle details`;

  renderDepChips('detail-parents', PARENTS[selectedId]);
  renderDepChips('detail-children', CHILDREN[selectedId]);
  document.getElementById('mobile-filter').value=activeFilter;
}

/* ============================================================================
   Frame-scheduled pan and deferred CSS-zoom commit
   ============================================================================ */
let zoom = 1;
let committedZoom = 1;
let panX = 0;
let panY = 0;
let rafId = null;
let zoomCommitTimer = null;
let pendingCommit = false;
let cameraFrame=0;
function cancelCamera(){if(cameraFrame)cancelAnimationFrame(cameraFrame);cameraFrame=0;}
function moveCamera(x,y,z,animate=true){
  cancelCamera();
  if(!animate||reducedMotion.matches){panX=x;panY=y;zoom=z;applyTransform(true);return;}
  const fromX=panX,fromY=panY,fromZ=zoom,start=performance.now();
  function frame(now){
    const t=Math.min(1,(now-start)/280),e=1-Math.pow(1-t,3);
    panX=fromX+(x-fromX)*e;panY=fromY+(y-fromY)*e;zoom=fromZ+(z-fromZ)*e;
    applyTransform(t===1);
    cameraFrame=t<1?requestAnimationFrame(frame):0;
  }
  cameraFrame=requestAnimationFrame(frame);
}
function updateMinimap(){
  const rect=visibleArea();
  const x=Math.min(WORLD_W,Math.max(0,-panX/zoom)),y=Math.min(WORLD_H,Math.max(0,-panY/zoom));
  const right=Math.min(WORLD_W,(rect.width-panX)/zoom),bottom=Math.min(WORLD_H,(rect.height-panY)/zoom);
  const viewport=document.getElementById('mini-viewport');
  for(const [key,val] of Object.entries({x,y,width:Math.max(0,right-x),height:Math.max(0,bottom-y)}))viewport.setAttribute(key,val);
}

function flushTransform() {
  if (SUPPORTS_CSS_ZOOM && stagePan) {
    stagePan.style.transform = `translate3d(${panX.toFixed(3)}px, ${panY.toFixed(3)}px, 0)`;
    if (pendingCommit) {
      committedZoom = zoom;
      stageWorld.style.zoom = committedZoom.toFixed(4);
      stageWorld.style.transform = 'none';
      pendingCommit = false;
    } else if (Math.abs(zoom - committedZoom) > 0.0005) {
      const ratio = zoom / committedZoom;
      stageWorld.style.transform = `scale(${ratio.toFixed(4)})`;
      clearTimeout(zoomCommitTimer);
      zoomCommitTimer = setTimeout(() => applyTransform(true), 110);
    }
  } else {
    stageWorld.style.zoom = '';
    stagePan.style.transform = `translate3d(${panX.toFixed(3)}px, ${panY.toFixed(3)}px, 0)`;
    stageWorld.style.transform = `scale(${zoom.toFixed(4)})`;
  }
  zoomReadout.textContent = `${Math.round(zoom * 100)}%`;
  updateMinimap();
}

function applyTransform(immediate = false) {
  if (immediate) {
    pendingCommit = true;
    clearTimeout(zoomCommitTimer);
  }
  if (!rafId) {
    rafId = requestAnimationFrame(() => {
      rafId = null;
      flushTransform();
    });
  }
}

function fitToView(animate=true, mode='all') {
  viewMode=mode;coreScope=mode==='core';syncViewButtons();
  const boundsH=mode==='core'?640:WORLD_H;
  const rect = canvasPane.getBoundingClientRect();
  if (rect.width < 20 || rect.height < 20) return;
  const pad = 20;
  const visibleH=visibleArea().height;
  const z=Math.max(.08,Math.min((rect.width-pad*2)/WORLD_W,(visibleH-pad*2)/boundsH,1.12));
  moveCamera((rect.width-WORLD_W*z)/2,Math.max(8,(visibleH-boundsH*z)/2),z,animate);
}

function setZoomAtClientPoint(nextZoom, clientX, clientY, immediate = false) {
  cancelCamera();
  const rect = canvasPane.getBoundingClientRect();
  const cx = (clientX ?? (rect.left + rect.width / 2)) - rect.left;
  const cy = (clientY ?? (rect.top + visibleArea().height / 2)) - rect.top;
  const clamped = Math.min(2.4, Math.max(0.08, nextZoom));
  const ratio = clamped / zoom;
  panX = cx - (cx - panX) * ratio;
  panY = cy - (cy - panY) * ratio;
  zoom = clamped;
  viewMode='custom';syncViewButtons();
  applyTransform(immediate);
}

function markManual(){viewMode='custom';syncViewButtons();}
function togglePanel(hide,id=null){
  cancelCamera();const before=visibleArea(),cx=(before.width/2-panX)/zoom,cy=(before.height/2-panY)/zoom;
  workspaceEl.classList.toggle('is-sidebar-hidden',hide);syncPanelButton();
  const after=visibleArea();
  panX=after.width/2-cx*zoom;panY=after.height/2-cy*zoom;
  if(viewMode==='all'||viewMode==='core')fitToView(false,viewMode);
  else {applyTransform(true);if(id)revealNode(id);}
}
function syncSheet(){document.getElementById('btn-sheet-toggle').setAttribute('aria-expanded',String(inspectorEl.classList.contains('is-sheet-open')));}
function setupPanZoom() {
  const pointers=new Map();let gesture=null,dragged=false;
  function snapshot(){
    const pts=[...pointers.values()];
    if(pts.length===1)gesture={x:pts[0].x,y:pts[0].y,px:panX,py:panY};
    else if(pts.length===2){
      const r=canvasPane.getBoundingClientRect(),x=(pts[0].x+pts[1].x)/2-r.left,y=(pts[0].y+pts[1].y)/2-r.top;
      gesture={dist:Math.max(1,Math.hypot(pts[0].x-pts[1].x,pts[0].y-pts[1].y)),z:zoom,wx:(x-panX)/zoom,wy:(y-panY)/zoom};
    }else gesture=null;
  }
  canvasPane.addEventListener('pointerdown',e=>{
    if(e.pointerType==='mouse'&&e.button!==0)return;
    if(pointers.size>=2)return;
    cancelCamera();
    if(!pointers.size)dragged=false;
    pointers.set(e.pointerId,{x:e.clientX,y:e.clientY,target:e.target.closest('.node-card')});
    // Capture on the original card to retain ordinary click activation.
    const target=e.target.closest('.node-card')||canvasPane;
    try{target.setPointerCapture(e.pointerId);}catch(_){}
    if(pointers.size===2){dragged=true;markManual();canvasPane.classList.add('is-panning');}
    snapshot();
  });
  canvasPane.addEventListener('selectstart',e=>e.preventDefault());
  canvasPane.addEventListener('dragstart',e=>e.preventDefault());
  canvasPane.addEventListener('pointermove',e=>{
    if(!pointers.has(e.pointerId)||!gesture)return;
    const prev=pointers.get(e.pointerId);pointers.set(e.pointerId,{...prev,x:e.clientX,y:e.clientY});
    const pts=[...pointers.values()];
    if(pts.length===1){
      const dx=e.clientX-gesture.x,dy=e.clientY-gesture.y;
      if(!dragged&&Math.hypot(dx,dy)<5)return;
      dragged=true;panX=gesture.px+dx;panY=gesture.py+dy;
    }else{
      const r=canvasPane.getBoundingClientRect(),x=(pts[0].x+pts[1].x)/2-r.left,y=(pts[0].y+pts[1].y)/2-r.top;
      zoom=Math.min(2.4,Math.max(.08,gesture.z*Math.hypot(pts[0].x-pts[1].x,pts[0].y-pts[1].y)/gesture.dist));
      panX=x-gesture.wx*zoom;panY=y-gesture.wy*zoom;dragged=true;
    }
    markManual();canvasPane.classList.add('is-panning');applyTransform();
  });
  function endPointer(e){
    if(!pointers.has(e.pointerId))return;
    pointers.delete(e.pointerId);if(dragged)suppressClickUntil=performance.now()+350;
    snapshot();if(!pointers.size){canvasPane.classList.remove('is-panning');applyTransform(true);}
  }
  for(const event of ['pointerup','pointercancel','lostpointercapture'])canvasPane.addEventListener(event,endPointer);
  canvasPane.addEventListener('wheel',e=>{
    e.preventDefault();
    const delta=e.deltaY*(e.deltaMode===1?16:e.deltaMode===2?visibleArea().height:1);
    setZoomAtClientPoint(zoom*Math.exp(-Math.max(-300,Math.min(300,delta))*.0018),e.clientX,e.clientY);
  },{passive:false});
  document.getElementById('btn-zoom-in').addEventListener('click', () => setZoomAtClientPoint(zoom * 1.18, undefined, undefined, true));
  document.getElementById('btn-zoom-out').addEventListener('click', () => setZoomAtClientPoint(zoom / 1.18, undefined, undefined, true));
  document.getElementById('btn-fit').addEventListener('click',()=>fitToView());
  document.getElementById('btn-core').addEventListener('click',()=>fitToView(true,'core'));
  document.getElementById('map-fit').addEventListener('click',()=>fitToView());
  const mini=document.getElementById('mini-map');
  function mapMove(e){
    const matrix=mini.getScreenCTM();if(!matrix)return;
    const p=new DOMPoint(e.clientX,e.clientY).matrixTransform(matrix.inverse()),r=visibleArea();
    markManual();moveCamera(r.width/2-p.x*zoom,r.height/2-p.y*zoom,zoom,false);
  }
  mini.addEventListener('pointerdown',e=>{e.preventDefault();mini.setPointerCapture(e.pointerId);mapMove(e);});
  mini.addEventListener('pointermove',e=>{if(mini.hasPointerCapture(e.pointerId))mapMove(e);});
  mini.addEventListener('keydown',e=>{const d={ArrowLeft:[60,0],ArrowRight:[-60,0],ArrowUp:[0,60],ArrowDown:[0,-60]}[e.key];if(d){e.preventDefault();markManual();moveCamera(panX+d[0],panY+d[1],zoom,false);}});
  document.getElementById('btn-focus').addEventListener('click',()=>focusNode(selectedId));
  document.getElementById('btn-toggle-sidebar').addEventListener('click',()=>togglePanel(!workspaceEl.classList.contains('is-sidebar-hidden')));
  document.getElementById('btn-sheet-toggle').addEventListener('click',()=>{
    const open=!inspectorEl.classList.contains('is-sheet-open');inspectorEl.classList.toggle('is-sheet-open',open);syncSheet();
    if(open)focusNode(selectedId);else {markManual();applyTransform(true);}
  });
  function setFilter(value){
    activeFilter=value;traceMode='all';document.getElementById('trace-mode').value='all';renderState();
  }
  document.querySelectorAll('.filter-btn').forEach(btn=>btn.addEventListener('click',()=>setFilter(btn.dataset.filter)));
  document.getElementById('mobile-filter').addEventListener('change',e=>setFilter(e.target.value));
  document.getElementById('legend-toggle').addEventListener('click',e=>{
    const open=document.body.classList.toggle('mobile-legend-open');e.currentTarget.setAttribute('aria-expanded',String(open));
    if(viewMode==='focus')focusNode(selectedId,false);else if(viewMode==='all'||viewMode==='core')fitToView(false,viewMode);else applyTransform(true);
  });
  canvasPane.addEventListener('keydown',e=>{
    if(e.target!==canvasPane)return;
    const d={ArrowLeft:[60,0],ArrowRight:[-60,0],ArrowUp:[0,60],ArrowDown:[0,-60]}[e.key];
    if(d){e.preventDefault();markManual();moveCamera(panX+d[0],panY+d[1],zoom,false);}
    else if(e.key==='+'||e.key==='='){e.preventDefault();setZoomAtClientPoint(zoom*1.18,undefined,undefined,true);}
    else if(e.key==='-'){e.preventDefault();setZoomAtClientPoint(zoom/1.18,undefined,undefined,true);}
  });
  window.addEventListener('resize',()=>{if(viewMode==='focus')focusNode(selectedId,false);else if(viewMode==='all'||viewMode==='core')fitToView(false,viewMode);else applyTransform(true);});
}

window.addEventListener('hashchange',()=>{const id=readHash();if(Object.hasOwn(NODES,id)){selectNode(id);focusNode(id);}});
window.__rerenderAllMath = () => {
  [...lanesLayer.children].forEach((el,i)=>{
    el.querySelector('.lane-title').innerHTML=tex(LANES[i].title);
    el.querySelector('.lane-sub').innerHTML=tex(LANES[i].sub);
  });
  Object.values(NODES).forEach(n=>{
    nodeEls[n.id].querySelector('.node-short').innerHTML=shortLabel(n);
    nodeEls[n.id].querySelector('.node-math').innerHTML=tex(n.math);
  });
  renderState();
};

initMinimap();
initDiagram();
renderState();
setupPanZoom();
function syncPanelButton(){
  const hidden=workspaceEl.classList.contains('is-sidebar-hidden');
  const btn=document.getElementById('btn-toggle-sidebar');
  btn.setAttribute('aria-expanded',String(!hidden));
  btn.textContent=hidden?'Show details':'Hide details';
}
if(window.innerWidth>860 && !initialId) workspaceEl.classList.add('is-sidebar-hidden');
syncPanelButton();syncSheet();
requestAnimationFrame(()=>{if(Object.hasOwn(NODES,initialId)){if(innerWidth<=860){inspectorEl.classList.add('is-sheet-open');syncSheet();}focusNode(selectedId,false);}else if(innerWidth<=860)focusNode(selectedId,false);else fitToView(false,'all');});
