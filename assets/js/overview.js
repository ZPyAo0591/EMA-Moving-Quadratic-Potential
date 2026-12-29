/* Overview-specific interactions: honest copy feedback and accessible local equation overflow. */
(() => {
  const copyBtn = document.getElementById('btn-copy-bib');
  const status = document.getElementById('copy-status');
  if (copyBtn && status) {
    let reset;
    copyBtn.addEventListener('click', async () => {
      clearTimeout(reset);
      const pre = copyBtn.closest('.bibtex-box').querySelector('pre');
      let ok = false;
      try {
        if (navigator.clipboard && window.isSecureContext) {
          await navigator.clipboard.writeText(pre.textContent); ok = true;
        }
      } catch (_) {}
      if (!ok) {
        const sel = getSelection();
        const range = document.createRange(); range.selectNodeContents(pre);
        sel.removeAllRanges(); sel.addRange(range);
        try { ok = document.execCommand('copy'); } catch (_) {}
        if (ok) sel.removeAllRanges();
      }
      copyBtn.textContent = ok ? 'Copied' : 'Copy';
      status.textContent = ok ? 'Copied to clipboard.' : 'Select and copy manually.';
      reset = setTimeout(() => { copyBtn.textContent = 'Copy'; status.textContent = ''; }, 3500);
    });
  }
  const boxes = [...document.querySelectorAll('.math-scroll')];
  function update() {
    for (const box of boxes) {
      const over = box.scrollWidth > box.clientWidth + 2;
      box.dataset.overflow = String(over);
      if (over) {
        box.tabIndex = 0; box.setAttribute('role','region');
        box.setAttribute('aria-label','Equation, scroll horizontally to read');
      } else {
        box.removeAttribute('tabindex'); if (box.classList.contains('scaling-math')) box.setAttribute('role','cell'); else box.removeAttribute('role'); box.removeAttribute('aria-label');
      }
      let hint = box.nextElementSibling;
      if (!hint?.classList.contains('math-scroll-hint')) {
        hint = document.createElement('div'); hint.className = 'math-scroll-hint';
        hint.textContent = 'Scroll horizontally to read the equation.';
        box.after(hint);
      }
      hint.hidden = !over;
    }
  }
  if ('ResizeObserver' in window) {
    const ro = new ResizeObserver(update);
    boxes.forEach(b => ro.observe(b));
  }
  const observer = new MutationObserver(() => {
    if (document.documentElement.dataset.mathReady === 'true') { observer.disconnect(); update(); }
  });
  observer.observe(document.documentElement,{attributes:true,attributeFilter:['data-math-ready']});
  addEventListener('resize',update,{passive:true});
  update();
})();
