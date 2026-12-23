"""Public CPU theory and demonstration figure interface."""
from .tracking import tracking_bound, historical_potential, schedules, optimizer_bounds
from .spectrum import directional_dispersion, spectral_sharpness, conditional_moments, predictive_representation, moments_prediction
from .risk import risk_decomposition, expected_risk, nonlinear_risk, correlated_history, lag_variance, expected_correlated
from .optimal_decay import minimax, quadratic_landscape, proxy_landscapes, proxy_optimal_memory
from .generalization import perturbation_memory, propagation, temporal_cancellation, paired_sgd, generalization_mechanisms, generalization_sweeps, dataset_variance, retained_exposure, dataset_sharpness, gap_transfer, one_epoch_memory
from .plot_io import check_trace_helpers
from .preview import cpu_preview
from .figures import main_figure, audit
from .common import configure_figures
