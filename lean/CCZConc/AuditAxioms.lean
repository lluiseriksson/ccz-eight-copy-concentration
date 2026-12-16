/-
  CCZConc/AuditAxioms.lean
  Axiom audit confirming ZERO sorryAx, ZERO Classical.choice, ZERO Lean.ofReduceBool (native_decide).
  Only standard Lean kernel axioms (subset of {propext, Quot.sound}) are permitted.
-/
import CCZConc.Field
import CCZConc.InvariantTheory
import CCZConc.Protocols
import CCZConc.Obstruction

namespace CCZConc.Audit

#print axioms CCZConc.phi6_bloch_identity
#print axioms CCZConc.prob_sum_lambda_stab
#print axioms CCZConc.refutation_two_thirds_gap
#print axioms CCZConc.prob_sum_lambda_csp
#print axioms CCZConc.cp_ceiling_n6_exact
#print axioms CCZConc.cp_ceiling_n7_exact
#print axioms CCZConc.cp_ceiling_n8_exact
#print axioms CCZConc.cp_ceiling_n9_exact
#print axioms CCZConc.gram_n10_offdiag_nonzero
#print axioms CCZConc.all_seven_paulis_commute
#print axioms CCZConc.proj2_sum_eq_two
#print axioms CCZConc.applyPauli_linear_add
#print axioms CCZConc.global_parity_completeness_universal
#print axioms CCZConc.lambda_stab_cptp_completeness_universal
#print axioms CCZConc.pauli_Z1_mul_Z2_eq_Z3_universal
#print axioms CCZConc.ksp_four_kraus_vector_completeness
#print axioms CCZConc.decode_B1_on_e1
#print axioms CCZConc.decode_B1_on_e3
#print axioms CCZConc.decode_B2_on_e1
#print axioms CCZConc.decode_B2_on_e3
#print axioms CCZConc.decode_B3_on_e1
#print axioms CCZConc.decode_B3_on_e3
#print axioms CCZConc.decode_B4_on_e1
#print axioms CCZConc.decode_B4_on_e3
#print axioms CCZConc.decode_B5_on_e1
#print axioms CCZConc.decode_B5_on_e3
#print axioms CCZConc.sector_S11_in_span_e1_e3
#print axioms CCZConc.sector_S01_in_span_e1_e3
#print axioms CCZConc.sector_S10_k0
#print axioms CCZConc.sector_S10_k2
#print axioms CCZConc.sector_S10_k4
#print axioms CCZConc.sector_S10_k6
#print axioms CCZConc.sector_S10_k8
#print axioms CCZConc.sector_S10_odd_zero
#print axioms CCZConc.ab_sum_matches_coeffS11
#print axioms CCZConc.ab_sum_matches_coeffS01
#print axioms CCZConc.ab_sum_matches_coeffS10
#print axioms CCZConc.dicke_poly_S11_eq
#print axioms CCZConc.dicke_poly_S01_eq
#print axioms CCZConc.dicke_poly_S10_eq
#print axioms CCZConc.ancilla_elimination_Z_operator
#print axioms CCZConc.ancilla_elimination_X_operator
#print axioms CCZConc.ancilla_elimination_Y_operator
#print axioms CCZConc.ancilla_elimination_norm2_half
#print axioms CCZConc.bell_v11_matches_buildV11_6
#print axioms CCZConc.etaMinus_support_exact
#print axioms CCZConc.pauliExpVal5_exact_all_256
#print axioms CCZConc.etaMinus_flat_pauli_spectrum
#print axioms CCZConc.commuting_pauli_proj_identity
#print axioms CCZConc.etaMinus_135_minor_stabilizer_certified
#print axioms CCZConc.etaMinus_120_hoggar_witness_certified
#print axioms CCZConc.etaMinus_rep_ccz_full_spectrum
#print axioms CCZConc.etaMinus_rep_hoggar_full_spectrum
#print axioms CCZConc.even_weight_triple_lemma

end CCZConc.Audit
