/* Local MathJax SVG rendering for static prose and dynamic theorem cards. */
(function () {
  const escape = s => String(s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;').replace(/"/g,'&quot;');
  function math(tex, display) {
    if (typeof window.MathJax?.tex2svg !== 'function') return `<span class="math-pending">${escape(tex)}</span>`;
    try {
      const node = window.MathJax.tex2svg(tex, {display});
      node.setAttribute('role','math');
      node.setAttribute('aria-label',tex);
      // IDs in local SVG caches must remain unique per occurrence. Use fresh output.
      return node.outerHTML;
    } catch (err) {
      console.error('Math rendering:', tex, err);
      return `<span class="math-error">${escape(tex)}</span>`;
    }
  }
  window.renderTexString = (str, display = false) => {
    if (!str) return '';
    if (display) return math(str, true);
    let result = '', end = 0;
    for (const m of str.matchAll(/\$\$([\s\S]+?)\$\$|\$([^$\n]+?)\$/g)) {
      result += escape(str.slice(end,m.index)) + math(m[1] ?? m[2], m[1] !== undefined);
      end = m.index + m[0].length;
    }
    return result + escape(str.slice(end));
  };
  let rendered=false;
  function renderPage() {
    if(rendered)return;
    rendered=true;
    if (window.MathJax.svgStylesheet && !document.getElementById('MJX-SVG-styles')) document.head.appendChild(window.MathJax.svgStylesheet());
    const walker = document.createTreeWalker(document.body, NodeFilter.SHOW_TEXT, {
      acceptNode(n) {
        if (!n.data.includes('$') || n.parentElement?.closest('script,style,pre,code,textarea,svg,mjx-container,.node-card,.lane-box,.inspector-body,.plot-stage,#kpi-omb-inf')) return NodeFilter.FILTER_REJECT;
        return NodeFilter.FILTER_ACCEPT;
      }
    });
    const nodes = [];
    while (walker.nextNode()) nodes.push(walker.currentNode);
    for (const n of nodes) {
      const template = document.createElement('template');
      template.innerHTML = window.renderTexString(n.data);
      n.replaceWith(template.content);
    }
    if (typeof window.__rerenderAllMath === 'function') window.__rerenderAllMath();
    document.documentElement.dataset.mathReady = 'true';
  }
  function fail(err){
    document.documentElement.dataset.mathReady='failed';
    const notice=document.createElement('p');notice.className='runtime-notice';notice.setAttribute('role','status');
    notice.textContent='Equation rendering is unavailable. Source notation is shown where possible.';
    document.querySelector('.site-nav')?.after(notice);
    console.error('MathJax startup:',err);
  }
  const ready = () => {
    const startup=window.MathJax?.startup?.promise;
    if(!startup){fail('Local MathJax bundle unavailable');return;}
    startup.then(renderPage).catch(fail);
  };
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded',ready,{once:true});
  else ready();
})();