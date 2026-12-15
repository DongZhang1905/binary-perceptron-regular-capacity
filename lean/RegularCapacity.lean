import RegularCapacity.Bounds.Scalar
import RegularCapacity.Bridge.Local
import RegularCapacity.Bridge.Payoff
import RegularCapacity.Bridge.Removal
import RegularCapacity.Columns.Compactness
import RegularCapacity.Columns.Join
import RegularCapacity.Endpoint.LiftLimit
import RegularCapacity.Endpoint.PartitionEvents
import RegularCapacity.Endpoint.RateEvents
import RegularCapacity.Endpoint.Rates
import RegularCapacity.Endpoint.RowLaw
import RegularCapacity.Entropy.Tail
import RegularCapacity.Initialization.Column
import RegularCapacity.Initialization.Projection
import RegularCapacity.Obstruction.Separation
import RegularCapacity.Obstruction.Upper
import RegularCapacity.Polarization.Extension
import RegularCapacity.Positive.Attainment
import RegularCapacity.Positive.Budget
import RegularCapacity.Projection.Canonical
import RegularCapacity.Projection.Lifts
import RegularCapacity.Projection.Process
import RegularCapacity.Projection.Scalar
import RegularCapacity.Remaining.Bound
import RegularCapacity.Remaining.Endpoint
import RegularCapacity.Remaining.Maximizer
import RegularCapacity.Spectral.Fixed
import RegularCapacity.Spectral.FixedRisk
import RegularCapacity.Spectral.JointRisk
import RegularCapacity.Spectral.Sequences
import RegularCapacity.Split.Perturbation
import RegularCapacity.Stationary.Assemble
import RegularCapacity.Tightness.Secondary
import RegularCapacity.Variance.Retiming
import RegularCapacity.Variance.Speed

/-! Lean proofs of selected components of the regular capacity argument.
See README.md for the mathematical scope and the hypotheses of each part. -/
