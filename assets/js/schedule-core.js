/* V35: DOM-independent Algorithm 1 (Eq. E.8, E.13, E.23) numerical kernel. */
window.EMA_SCHEDULE = (() => {
function computeOneMinusBetaInf(N, b) {
  return (2 * b) / (N + b);
}

function gammaForVariant(N, b, variant) {
  if (variant === 'regret') {
    return ((Math.sqrt(11) - Math.sqrt(2)) / 3) * Math.sqrt(1 + b / N);
  }
  return 1;
}

function lrAtFraction(frac, totalEp, sched) {
  if (sched === 'constant') return 1;
  if (sched === 'step') return Math.pow(0.1, Math.floor(frac * totalEp / 30 + 1e-12));
  // Positive cosine at every executed update t=0,...,T-1.
  return Math.pow(Math.cos(Math.PI * frac / 2), 2);
}

function clockIncrement(t, T, E, sched) {
  // All supported LR schedules start at peak 1 and are nonincreasing, so max_{s<=t} alpha_s = 1.
  return Math.sqrt(lrAtFraction(t / T, E, sched));
}

function alg1GainFromClock(a, n, N, b, gamma) {
  if (n <= 0 || a <= 0) return 0;
  return Math.min(1, (a / n) * Math.max(1, gamma * Math.sqrt((2 * b * n) / (N + b))));
}

function e4GainFromClock(a, n, ombInf) {
  if (n <= 0 || a <= 0) return 0;
  return Math.min(1, Math.max(a / n, ombInf * a));
}

const clockCache = new Map();
function buildClock(T, E, sched) {
  const key = [T, E, sched].join('/');
  if (clockCache.has(key)) return clockCache.get(key);
  const stepsPerEp = Math.max(1, Math.round(T / Math.max(1, E)));
  const exact = T <= 250000;
  let info;
  if (exact) {
    const cumN = new Float64Array(T);
    let acc = 0;
    for (let t = 0; t < T; t++) {
      acc += clockIncrement(t, T, E, sched);
      cumN[t] = acc;
    }
    info = { exact: true, T, E, sched, cumN };
  } else {
    // Store midpoint blocks split at step-LR boundaries for huge horizons.
    const stride = Math.ceil((T - 1) / 16000);
    const starts = [0];
    const ends = [1];
    const aVals = [1];
    const prefixBefore = [0];
    let acc = 1;
    for (let t = 1; t < T;) {
      let len = Math.min(stride, T - t);
      if (sched === 'step') {
        const next = (Math.floor(t / (30 * stepsPerEp)) + 1) * 30 * stepsPerEp;
        len = Math.min(len, Math.max(1, next - t));
      }
      const aMid = clockIncrement(t + (len - 1) / 2, T, E, sched);
      starts.push(t);
      ends.push(t + len);
      aVals.push(aMid);
      prefixBefore.push(acc);
      acc += aMid * len;
      t += len;
    }
    info = { exact: false, T, E, sched, starts, ends, aVals, prefixBefore, totalN: acc };
  }
  if (clockCache.size > 40) clockCache.clear();
  clockCache.set(key, info);
  return info;
}

function clockAt(t, clock) {
  const idx = Math.max(0, Math.min(clock.T - 1, Math.round(t)));
  const a = clockIncrement(idx, clock.T, clock.E, clock.sched);
  if (clock.exact) return { a, n: clock.cumN[idx] };
  if (idx === 0) return { a: 1, n: 1 };
  const { starts, ends, aVals, prefixBefore } = clock;
  let lo = 0, hi = starts.length - 1;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (starts[mid] <= idx) lo = mid; else hi = mid - 1;
  }
  const n = prefixBefore[lo] + aVals[lo] * (idx - starts[lo] + 1);
  return { a, n };
}

function gain(t, T, E, sched, N, b, variant = 'risk', clock = null) {
  const clk = clock || buildClock(T, E, sched);
  const { a, n } = clockAt(t, clk);
  const gamma = gammaForVariant(N, b, variant);
  return alg1GainFromClock(a, n, N, b, gamma);
}

function gainE4(t, T, E, sched, ombInf, clock = null) {
  const clk = clock || buildClock(T, E, sched);
  const { a, n } = clockAt(t, clk);
  return e4GainFromClock(a, n, ombInf);
}

function constantMass(beta, T) {
  if (beta === 0) return 1;
  return (1 - beta) / (1 + beta) * (-Math.expm1(2 * T * Math.log(beta)));
}

function findCrossoverStep(N, b, gamma, clock) {
  const threshold = (N + b) / (2 * b * gamma * gamma);
  if (clock.exact) {
    const { cumN, T } = clock;
    if (cumN[T - 1] < threshold) return T;
    let lo = 0, hi = T - 1;
    while (lo < hi) {
      const mid = (lo + hi) >> 1;
      if (cumN[mid] >= threshold) hi = mid; else lo = mid + 1;
    }
    return lo;
  }
  const { starts, ends, aVals, prefixBefore, T, totalN } = clock;
  if (totalN < threshold) return T;
  for (let i = 0; i < starts.length; i++) {
    const blockEndN = prefixBefore[i] + aVals[i] * (ends[i] - starts[i]);
    if (blockEndN >= threshold) {
      if (aVals[i] <= 0) return starts[i];
      const offset = Math.max(0, Math.ceil((threshold - prefixBefore[i]) / aVals[i]) - 1);
      return Math.min(ends[i] - 1, starts[i] + offset);
    }
  }
  return T;
}

const cache = new Map();
function simulateAlg1Metrics(N, b, E, sched, variant = 'risk') {
  const mode = variant === 'regret' ? 'regret' : 'risk';
  const key = [N, b, E, sched, mode].join('/');
  if (cache.has(key)) return cache.get(key);
  const stepsPerEp = Math.max(1, Math.ceil(N / b));
  const T = E * stepsPerEp;
  const ombInf = computeOneMinusBetaInf(N, b);
  const gamma = gammaForVariant(N, b, mode);
  const clock = buildClock(T, E, sched);
  const approximate = !clock.exact;

  let q2 = 1;
  if (clock.exact) {
    const { cumN } = clock;
    for (let t = 1; t < T; t++) {
      const a = clockIncrement(t, T, E, sched);
      const h = alg1GainFromClock(a, cumN[t], N, b, gamma);
      const beta = 1 - h;
      q2 = beta * beta * q2 + h * h;
    }
  } else {
    const { starts, ends, aVals, prefixBefore } = clock;
    for (let i = 1; i < starts.length; i++) {
      const len = ends[i] - starts[i];
      const a = aVals[i];
      const nMid = prefixBefore[i] + a * ((len + 1) / 2);
      const h = alg1GainFromClock(a, nMid, N, b, gamma);
      if (h === 0) continue;
      if (h >= 1) {
        q2 = 1;
        continue;
      }
      const z = 2 * len * Math.log1p(-h);
      const decay = Math.exp(z);
      q2 = q2 * decay + (h / (2 - h)) * (-Math.expm1(z));
    }
  }

  let lo = 0, hi = 1;
  for (let i = 0; i < 55; i++) {
    const mid = (lo + hi) / 2;
    if (constantMass(mid, T) > q2) lo = mid; else hi = mid;
  }
  const optConstBeta = q2 >= 1 ? 0 : (lo + hi) / 2;
  const endOmb = gain(T - 1, T, E, sched, N, b, mode, clock);
  const tCross = findCrossoverStep(N, b, gamma, clock);
  const epCross = tCross / stepsPerEp;
  const nCross = (N + b) / (2 * b * gamma * gamma);
  const result = {
    T,
    stepsPerEp,
    ombInf,
    gamma,
    variant: mode,
    q2,
    optConstBeta,
    optWinEp: 1 / (1 - optConstBeta) / stepsPerEp,
    endOmb,
    tCross,
    epCross,
    nCross,
    approximate,
    clock,
    regime: sched === 'constant' ? 'Constant LR' : sched === 'step' ? 'Step scaling' : 'Cosine scaling',
    regimeCls: sched === 'constant' ? 'is-ceiling' : 'is-freeze',
  };
  if (cache.size > 80) cache.clear();
  cache.set(key, result);
  return result;
}

return {
  computeOneMinusBetaInf,
  gammaForVariant,
  lrAtFraction,
  clockIncrement,
  buildClock,
  clockAt,
  gain,
  gainE4,
  constantMass,
  simulateAlg1Metrics,
};
})();
