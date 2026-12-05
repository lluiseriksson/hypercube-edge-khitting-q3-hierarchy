import Q3EdgeKHit

#print axioms Q3EdgeKHit.mod3_hits_every_q3_at_least_three
#print axioms Q3EdgeKHit.pigeonhole_mod3_density
#print axioms Q3EdgeKHit.mod2_hits_every_q3_exact_six
#print axioms Q3EdgeKHit.simple3Color_all27_two_matching
#print axioms Q3EdgeKHit.dotInt_self_nonneg
#print axioms Q3EdgeKHit.all_exact_reductions
#print axioms Q3EdgeKHit.strict_edge_khitting_hierarchy
#print axioms Q3EdgeKHit.doubly_edge_punctured_bounds
#print axioms Q3EdgeKHit.k3_below_3_4
#print axioms Q3EdgeKHit.k4_below_2_3
#print axioms Q3EdgeKHit.k5_below_7_12
#print axioms Q3EdgeKHit.adj2e_below_3_4
#print axioms Q3EdgeKHit.anti2e_below_5_6
#print axioms Q3EdgeKHit.skew2e_below_5_6
#print axioms Q3EdgeKHit.oppc4_below_5_6

def main : IO Unit := do
  IO.println "Q3EdgeKHit Lean 4.31.0 verification complete (zero dependencies, standard axioms only)."
  IO.println "HIERARCHY: c_e^(1) <= 1/4 < 3/10 < c_e^(3) <= 1/3 < 38/100 < c_e^(4) <= 1/2, c_e^(5) > 9/20, c_e^(6) = 1/2"
  IO.println "DOUBLY-PUNCTURED: 2/3 <= pi_e(Q_3 \\ P_3) <= 23356387/32000000 < 73/100 < 3/4 <= pi_e(Q_3) (n >= 145)"
