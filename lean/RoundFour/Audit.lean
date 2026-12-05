import RoundFour.Bounds
import RoundFour.UniformGap
import RoundFour.DoubleCut
import RoundFour.SymmetricThreshold
import RoundFour.FractionalCover
import RoundFour.Endpoint
import RoundFour.ActualGap
import RoundFour.TensorVariance
import RoundFour.TensorEnergy
import RoundFour.CompleteCounting
import RoundFour.ProductGraph
import RoundFour.ProductGap
import RoundFour.CompletePenalty
import RoundFour.ProductActual

/-! Integrated audit for the new finite algebra and actual signed double-cover game.
No external hardness premise is given as a Lean axiom. -/

#print axioms ShapleySigned.RoundFour.lower_le_price
#print axioms ShapleySigned.RoundFour.price_le_uniform_side
#print axioms ShapleySigned.RoundFour.uniform_bracket_factor
#print axioms ShapleySigned.RoundFour.symmetric_bracket_factor
#print axioms ShapleySigned.RoundFour.price_below_baseline_forces
#print axioms ShapleySigned.RoundFour.tensor_no_baseline
#print axioms ShapleySigned.RoundFour.tensor_yes_strict_gap
#print axioms ShapleySigned.RoundFour.section_ratio_small
#print axioms ShapleySigned.RoundFour.in_price_at_half_eq
#print axioms ShapleySigned.RoundFour.one_center_ratio_lower
#print axioms ShapleySigned.RoundFour.zero_meet_join
#print axioms ShapleySigned.RoundFour.SignedGraph.liftBase
#print axioms ShapleySigned.RoundFour.SignedGraph.matchCut_labMass
#print axioms ShapleySigned.RoundFour.SignedGraph.lab_projection_le
#print axioms ShapleySigned.RoundFour.SignedGraph.encode_mass
#print axioms ShapleySigned.RoundFour.SignedGraph.encode_matchCut
#print axioms ShapleySigned.RoundFour.SignedGraph.encode_supply
#print axioms ShapleySigned.RoundFour.SignedGraph.attained_beta
#print axioms ShapleySigned.RoundFour.SignedGraph.stable_at_lower
#print axioms ShapleySigned.RoundFour.SignedGraph.symmetric_threshold_of_beta
#print axioms ShapleySigned.RoundFour.SignedGraph.symmetric_threshold
#print axioms ShapleySigned.RoundFour.SignedGraph.low_price_decode
#print axioms ShapleySigned.RoundFour.SignedGraph.any_low_blocker_decode
#print axioms ShapleySigned.RoundFour.Fractional.completion_identity
#print axioms ShapleySigned.RoundFour.Fractional.support_charge_bound
#print axioms ShapleySigned.RoundFour.Fractional.optimal_full_packing
#print axioms ShapleySigned.RoundFour.Fractional.full_support_packing
#print axioms ShapleySigned.RoundFour.Fractional.full_support_cost
#print axioms ShapleySigned.RoundFour.Fractional.exact_degree_packing
#print axioms ShapleySigned.RoundFour.Fractional.fractional_weak_duality
#print axioms ShapleySigned.RoundFour.Fractional.attained_full_cost
#print axioms ShapleySigned.RoundFour.Fractional.actual_fractional_cover_lower
#print axioms ShapleySigned.RoundFour.ActualGap.actual_threshold_attained
#print axioms ShapleySigned.RoundFour.ActualGap.no_actual_baseline
#print axioms ShapleySigned.RoundFour.ActualGap.yes_actual_gap
#print axioms ShapleySigned.RoundFour.ActualGap.estimator_gap
#print axioms ShapleySigned.RoundFour.Tensor.variance_centered
#print axioms ShapleySigned.RoundFour.Tensor.variance_split
#print axioms ShapleySigned.RoundFour.Tensor.variance_mean_le_mean_variance
#print axioms ShapleySigned.RoundFour.Tensor.variance_tensor_le
#print axioms ShapleySigned.RoundFour.Tensor.variance_binary
#print axioms ShapleySigned.RoundFour.Tensor.tensor_energy_sound
#print axioms ShapleySigned.RoundFour.Tensor.avg_box
#print axioms ShapleySigned.RoundFour.Tensor.box_energy_exact
#print axioms ShapleySigned.RoundFour.CompleteCounting.bit_mass
#print axioms ShapleySigned.RoundFour.CompleteCounting.offdiag_degree
#print axioms ShapleySigned.RoundFour.CompleteCounting.offdiag_cut
#print axioms ShapleySigned.RoundFour.Tensor.Graph.product_energy
#print axioms ShapleySigned.RoundFour.Tensor.domain_card
#print axioms ShapleySigned.RoundFour.Tensor.Graph.product_weight_nonneg
#print axioms ShapleySigned.RoundFour.Tensor.Graph.product_sound
#print axioms ShapleySigned.RoundFour.Tensor.Graph.product_box
#print axioms ShapleySigned.RoundFour.Tensor.normalized_cut_count
#print axioms ShapleySigned.RoundFour.Tensor.product_no_domination
#print axioms ShapleySigned.RoundFour.Tensor.product_box_yes_data
#print axioms ShapleySigned.RoundFour.Tensor.product_box_price_gap
#print axioms ShapleySigned.RoundFour.CompletePenalty.SupplyGraph.game_degree
#print axioms ShapleySigned.RoundFour.CompletePenalty.SupplyGraph.game_cut
#print axioms ShapleySigned.RoundFour.CompletePenalty.SupplyGraph.game_base
#print axioms ShapleySigned.RoundFour.CompletePenalty.SupplyGraph.complete_no_threshold
#print axioms ShapleySigned.RoundFour.ProductActual.actual_product_no
#print axioms ShapleySigned.RoundFour.ProductActual.actual_product_yes
#print axioms ShapleySigned.RoundFour.ProductActual.product_threshold_attained
#print axioms ShapleySigned.RoundFour.ProductActual.actual_product_numeric_gap
