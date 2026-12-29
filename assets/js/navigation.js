/* Round 2: native navigation + dynamic sticky offsets + reading location.
   Native browser scrolling owns animation, interruption and history restoration. */
(() => {
  const nav = document.querySelector('.site-nav');
  const reading = document.querySelector('.reading-nav');
  if (!nav) return;
  const root = document.documentElement;
  const desktop = matchMedia('(min-width: 761px)');
  const links = reading ? [...reading.querySelectorAll('a[href^="#"]')] : [];
  const sections = links.map(a => document.getElementById(a.hash.slice(1))).filter(Boolean);
  let offset = 0, pending = false, lastId = null;
  function updateOffset() {
    const navHeight = Math.ceil(nav.getBoundingClientRect().height);
    root.style.setProperty('--nav-height', `${navHeight}px`);
    offset = navHeight + (reading && desktop.matches ? Math.ceil(reading.getBoundingClientRect().height) : 0) + 16;
    root.style.setProperty('--anchor-offset', `${offset}px`);
    queueCurrent();
  }
  function updateCurrent() {
    pending = false;
    if (!sections.length) return;
    const y = window.scrollY, bottom = y + innerHeight >= root.scrollHeight - 3;
    let active = sections[0];
    for (const section of sections) {
      if (section.getBoundingClientRect().top <= offset + 12) active = section;
    }
    if (bottom) active = sections[sections.length - 1];
    if (active.id === lastId) return;
    lastId = active.id;
    for (const a of links) {
      if (a.hash === '#' + active.id) a.setAttribute('aria-current','location');
      else a.removeAttribute('aria-current');
    }
  }
  function queueCurrent() {
    if (!pending) { pending = true; requestAnimationFrame(updateCurrent); }
  }
  if ('ResizeObserver' in window) {
    const ro = new ResizeObserver(updateOffset);
    ro.observe(nav);
    if (reading) ro.observe(reading);
  }
  desktop.addEventListener('change',updateOffset);
  addEventListener('resize',updateOffset,{passive:true});
  addEventListener('scroll',queueCurrent,{passive:true});
  addEventListener('pageshow',updateOffset);
  addEventListener('hashchange',queueCurrent);
  updateOffset();

  // Direct fragment loads can precede asynchronous formula layout.
  // Correct the initial position once, but never after the reader intervenes
  // or on history traversal (where native scroll restoration takes priority).
  if (!reading || !location.hash) return;
  const initialHash = location.hash;
  const navigation = performance.getEntriesByType('navigation')[0];
  if (navigation?.type === 'back_forward') return;
  let initialTarget;
  try { initialTarget = document.getElementById(decodeURIComponent(initialHash.slice(1))); }
  catch (_) { return; }
  if (!initialTarget) return;
  let interacted = false;
  const events = ['pointerdown','wheel','touchstart','keydown'];
  const mark = () => { interacted = true; };
  for (const event of events) addEventListener(event,mark,{passive:true,once:true});
  const finish = () => {
    for (const event of events) removeEventListener(event,mark);
    if (interacted || location.hash !== initialHash) return;
    updateOffset();
    initialTarget.scrollIntoView({behavior:'instant',block:'start'});
    queueCurrent();
  };
  if (root.dataset.mathReady === 'true') requestAnimationFrame(finish);
  else {
    const observer = new MutationObserver(() => {
      if (root.dataset.mathReady === 'true') { observer.disconnect(); requestAnimationFrame(finish); }
      else if(root.dataset.mathReady==='failed'){observer.disconnect();for(const event of events)removeEventListener(event,mark);}
    });
    observer.observe(root,{attributes:true,attributeFilter:['data-math-ready']});
    // If math fails to load, keep native navigation rather than forcing a late jump.
    setTimeout(() => { observer.disconnect(); for (const event of events) removeEventListener(event,mark); },10000);
  }
})();
