import OddPerfect

set_option format.width 140
open OPN

#check OPN.theorem51_general
#check OPN.theorem51_linear
#check OPN.theorem51_square
#check OPN.theorem51_non_linear
#check OPN.no_double_return
#check OPN.short_return_estimates
#check OPN.theorem61
#check OPN.theorem61_593
#check OPN.consequences
#check OPN.corollary71
#check OPN.g3_bound
#check OPN.radical_reduction
#check OPN.caseII
#check OPN.caseIII
#check OPN.pair_reductions
#check OPN.second_external
#check OPN.theorem81_general
#check OPN.theorem91_g3
#check OPN.growth0
#check OPN.growth1
#check OPN.growth2
#check OPN.growth3
#check OPN.lemma63_two
#check OPN.lemma63_minima
#check OPN.caseI
#check OPN.last_target
#print OPN.OddPerfect
#print OPN.Exact
#print OPN.Prime
#print OPN.divisors
#print OPN.primeTest
#print OPN.primeList
#print OPN.mulList
#print OPN.rad
#print OPN.sigma
#print OPN.Target
#print OPN.Growth
#print OPN.B8

#print axioms OPN.theorem51_general
#print axioms OPN.theorem51_linear
#print axioms OPN.theorem51_square
#print axioms OPN.theorem51_non_linear
#print axioms OPN.theorem61
#print axioms OPN.theorem61_593
#print axioms OPN.corollary71
#print axioms OPN.theorem91_g3
#print axioms OPN.Prime.split
#print axioms OPN.Prime.power_divisor
#print axioms OPN.pos_factor
#print axioms OPN.dvd_cut
#print axioms OPN.pow_compare
#print axioms OPN.pow_compare_lt
#print axioms OPN.F_pos
#print axioms OPN.F_upper
#print axioms OPN.F_mod
#print axioms OPN.nine_not_dvd_F
#print axioms OPN.F_mod_three
#print axioms OPN.F_divisor_mod_three
#print axioms OPN.prime_F_residue
#print axioms OPN.caseI_return
#print axioms OPN.caseI
#print axioms OPN.caseII
#print axioms OPN.caseIII_sizes
#print axioms OPN.last_branch
#print axioms OPN.last_target
#print axioms OPN.geo_split
#print axioms OPN.linear_cofactor
#print axioms OPN.linear_rest
#print axioms OPN.linear_component
#print axioms OPN.bound593
#print axioms OPN.exponent_gap
#print axioms OPN.count_lower
#print axioms OPN.three_fifths
#print axioms OPN.consequences
#print axioms OPN.growth0
#print axioms OPN.supply_size
#print axioms OPN.weight_cost
#print axioms OPN.W_take
#print axioms OPN.W_skip
#print axioms OPN.supply_pair
#print axioms OPN.two_copy_cost
#print axioms OPN.mem_div
#print axioms OPN.primeTest_spec
#print axioms OPN.div_nodup
#print axioms OPN.split_divisors
#print axioms OPN.sigma_mul
#print axioms OPN.Prime.dvd_pow
#print axioms OPN.prime_in_rows
#print axioms OPN.sigma_as_product
#print axioms OPN.primeList_perm
#print axioms OPN.rad_as_product
#print axioms OPN.perfect_iff
#print axioms OPN.exists_prime
#print axioms OPN.factor_odd
#print axioms OPN.OddPerfect.rows
#print axioms OPN.exact_in_rows
#print axioms OPN.rad_of_divisor
#print axioms OPN.exists_exact
#print axioms OPN.exact_unique
#print axioms OPN.Exact.mul
#print axioms OPN.vp_spec
#print axioms OPN.incoming_row
#print axioms OPN.excess_bound
#print axioms OPN.lemma62_step0
#print axioms OPN.packed
#print axioms OPN.separated_minimum
#print axioms OPN.succ_power
#print axioms OPN.fixed_exponent
#print axioms OPN.pos_power_mod
#print axioms OPN.row_nonunit
#print axioms OPN.growth_step
#print axioms OPN.growth1
#print axioms OPN.growth2
#print axioms OPN.growth3
#print axioms OPN.geo_factor
#print axioms OPN.lift_geo
#print axioms OPN.pow_div_of_geo
#print axioms OPN.unit_row_gcd
#print axioms OPN.lemma63_two
#print axioms OPN.lemma63_minima
#print axioms OPN.minima_or_growth
#print axioms OPN.Band.small
#print axioms OPN.mixed_tail
#print axioms OPN.short_order
#print axioms OPN.no_power_in_prime_row
#print axioms OPN.caseIII
#print axioms OPN.pair_close
#print axioms OPN.pair_no_return
#print axioms OPN.pair_moderate
#print axioms OPN.pair_supply
#print axioms OPN.W_pos
#print axioms OPN.thick_low
#print axioms OPN.large_euler
#print axioms OPN.weight_identity
#print axioms OPN.weight_suffices
#print axioms OPN.high_supplier
#print axioms OPN.reduced_weight
#print axioms OPN.no_direct_return
#print axioms OPN.subset_ratio
#print axioms OPN.no_square_supplier
#print axioms OPN.square_frame
#print axioms OPN.moderate_ratio
#print axioms OPN.square_radical
#print axioms OPN.small_special
#print axioms OPN.radical_reduction
#print axioms OPN.expansion
#print axioms OPN.no_double_return
#print axioms OPN.short_return_bound
#print axioms OPN.short_return_estimates
#print axioms OPN.pair_offset
#print axioms OPN.pair_reductions
#print axioms OPN.second_external
#print axioms OPN.geo_id
#print axioms OPN.geo_pos
#print axioms OPN.geo_low
#print axioms OPN.geo_gt
#print axioms OPN.geo_upper
#print axioms OPN.geo_coprime
#print axioms OPN.geo_mod
#print axioms OPN.geo_pair
#print axioms OPN.Good.tail
#print axioms OPN.Good.head
#print axioms OPN.prod_perm
#print axioms OPN.Perfect.perm
#print axioms OPN.prod_low
#print axioms OPN.N_pos
#print axioms OPN.prod_gt
#print axioms OPN.prod_append
#print axioms OPN.prod_dvd
#print axioms OPN.row_supplier
#print axioms OPN.N_odd
#print axioms OPN.even_row
#print axioms OPN.no_four
#print axioms OPN.other_even
#print axioms OPN.euler
#print axioms OPN.cut
#print axioms OPN.g3_bound
#print axioms OPN.spacing
#print axioms OPN.geo_two
#print axioms OPN.single_supplier
#print axioms OPN.two_suppliers
#print axioms OPN.square_component
#print axioms OPN.F_square_dvd
#print axioms OPN.square_local
#print axioms OPN.cancel_left
#print axioms OPN.prime_coprime
#print axioms OPN.geo_cancel
#print axioms OPN.Frame.nonempty
#print axioms OPN.Frame.good
#print axioms OPN.Frame.thick
#print axioms OPN.Frame.perm
#print axioms OPN.Frame.move
#print axioms OPN.Frame.outside
#print axioms OPN.Frame.distinct
#print axioms OPN.two_roots
#print axioms OPN.double_root
#print axioms OPN.split_supply
#print axioms OPN.inside8_exact
#print axioms OPN.B8_zero
#print axioms OPN.ordinary_square
#print axioms OPN.theorem81_general
