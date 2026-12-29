# EMA: Gradient Descent on Moving Quadratic Potentials

## Directory structure
```text
.
├── .nojekyll
├── index.html
├── roadmap/index.html
├── schedule/index.html
├── assets/
│   ├── css/
│   │   ├── tokens.css         # Approved Ocean Blue design tokens
│   │   ├── styles.css         # Legacy structural rules
│   │   ├── design-system.css  # Shared components and compatibility overrides
│   │   ├── navigation.css     # Navigation, focus, reduced motion, fallbacks
│   │   ├── overview.css       # Overview composition
│   │   ├── roadmap.css        # Roadmap composition
│   │   └── schedule.css       # Schedule Explorer composition
│   ├── js/
│   │   ├── math-config.js / math-render.js
│   │   ├── navigation.js / overview.js
│   │   ├── roadmap-data.js    # 30 nodes, 46 edges, geometry and adjacency
│   │   ├── roadmap.js         # Graph UI, camera, inspector and trace
│   │   ├── schedule-core.js   # Numerical kernel, no DOM access
│   │   └── schedule.js        # Controls, chart, readout and CSV
│   └── vendor/               # Local MathJax and Plotly bundles / notices
└── tests/regression.cjs      # Optional Node regression, no npm install
```

