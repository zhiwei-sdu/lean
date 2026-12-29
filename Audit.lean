import PlanarTiling

/-! Dependency audit for the public theorem list. See MainAudit.lean for types. -/

-- PlanarTiling/Paper.lean
#print axioms PlanarTiling.Paper.theorem1
#print axioms PlanarTiling.Paper.theorem2
#print axioms PlanarTiling.Paper.theorem1_sum
#print axioms PlanarTiling.Paper.theorem2_sum
-- PlanarTiling/TorsionClasses.lean
#print axioms PlanarTiling.Paper.separation
-- PlanarTiling/PaperLayers.lean
#print axioms PlanarTiling.Paper.layer_dense
#print axioms PlanarTiling.Paper.valid_congr
#print axioms PlanarTiling.Paper.projected_layers
-- PlanarTiling/PaperDecomposition.lean
#print axioms PlanarTiling.Paper.proposition41
-- PlanarTiling/PaperFixedRegion.lean
#print axioms PlanarTiling.Paper.fixedRegion_binary
-- PlanarTiling/CompactMasks.lean
#print axioms PlanarTiling.CompactMasks.parameters
#print axioms PlanarTiling.CompactMasks.counts
#print axioms PlanarTiling.CompactMasks.digits₀
#print axioms PlanarTiling.CompactMasks.digits₁
#print axioms PlanarTiling.CompactMasks.valid₀
#print axioms PlanarTiling.CompactMasks.valid₁
#print axioms PlanarTiling.CompactMasks.residue₀
#print axioms PlanarTiling.CompactMasks.residues
#print axioms PlanarTiling.CompactMasks.count_residue
#print axioms PlanarTiling.CompactMasks.multiples
#print axioms PlanarTiling.CompactMasks.level
#print axioms PlanarTiling.CompactMasks.integerLevel
#print axioms PlanarTiling.CompactMasks.column_inj
#print axioms PlanarTiling.CompactMasks.both_nodup
#print axioms PlanarTiling.CompactMasks.mem₀
#print axioms PlanarTiling.CompactMasks.mem₁
#print axioms PlanarTiling.CompactMasks.cyclic_level
#print axioms PlanarTiling.CompactMasks.excludes_gaps
-- PlanarTiling/CompactGeometry.lean
#print axioms PlanarTiling.CompactMasks.recover_base
#print axioms PlanarTiling.CompactMasks.cell_rule
#print axioms PlanarTiling.CompactMasks.paired_cells
#print axioms PlanarTiling.CompactMasks.slab_meas
#print axioms PlanarTiling.CompactMasks.slab_unique
#print axioms PlanarTiling.CompactMasks.positive_D
#print axioms PlanarTiling.CompactMasks.vertical_length
#print axioms PlanarTiling.CompactMasks.slab_volume
-- PlanarTiling/CompactArea.lean
#print axioms PlanarTiling.CompactMasks.family_vol
#print axioms PlanarTiling.CompactMasks.family_meas
#print axioms PlanarTiling.CompactMasks.family_bdd
#print axioms PlanarTiling.CompactMasks.paper_area
#print axioms PlanarTiling.CompactMasks.paper_admissible
-- PlanarTiling/CompactBoxes.lean
#print axioms PlanarTiling.CompactMasks.edge_indices
#print axioms PlanarTiling.CompactMasks.zero_merged
#print axioms PlanarTiling.CompactMasks.right_split
#print axioms PlanarTiling.CompactMasks.unchanged
-- PlanarTiling/CompactRectangles.lean
#print axioms PlanarTiling.CompactMasks.index_count
#print axioms PlanarTiling.CompactMasks.box_union
#print axioms PlanarTiling.CompactMasks.rectangles420
#print axioms PlanarTiling.CompactMasks.geometry
-- PlanarTiling/Area.lean
#print axioms PlanarTiling.family_vol
#print axioms PlanarTiling.family_meas
#print axioms PlanarTiling.family_bdd
#print axioms PlanarTiling.star_area
#print axioms PlanarTiling.star_admissible
-- PlanarTiling/Assembly.lean
#print axioms PlanarTiling.synchronize
#print axioms PlanarTiling.regroup_bijective
#print axioms PlanarTiling.assemble
#print axioms PlanarTiling.A_of_decomposition
-- PlanarTiling/Centers.lean
#print axioms PlanarTiling.Construction.active_mod
#print axioms PlanarTiling.Construction.center_unique
#print axioms PlanarTiling.Construction.lift_active
#print axioms PlanarTiling.Construction.lift_inj
#print axioms PlanarTiling.Construction.decode_injective
#print axioms PlanarTiling.Construction.decode_range
#print axioms PlanarTiling.Construction.decode_eq
#print axioms PlanarTiling.Construction.present_centers
-- PlanarTiling/Coverage.lean
#print axioms PlanarTiling.Construction.section_active
#print axioms PlanarTiling.Construction.horiz_coords
#print axioms PlanarTiling.Construction.hit
#print axioms PlanarTiling.Construction.covers_of_horizontal
#print axioms PlanarTiling.Construction.reduce_option
#print axioms PlanarTiling.Construction.horizontal_of_finite
-- PlanarTiling/Floors.lean
#print axioms PlanarTiling.floor_iff
-- PlanarTiling/Geometry.lean
#print axioms PlanarTiling.alpha_range
#print axioms PlanarTiling.D_pos
#print axioms PlanarTiling.offset_range
#print axioms PlanarTiling.distinct_cells
#print axioms PlanarTiling.slab_mem
#print axioms PlanarTiling.star_eq
#print axioms PlanarTiling.slab_meas
#print axioms PlanarTiling.piece_disj
#print axioms PlanarTiling.slab_unique
#print axioms PlanarTiling.vertical_length
#print axioms PlanarTiling.slab_volume
-- PlanarTiling/IntegerLevel.lean
#print axioms PlanarTiling.IntegerLevel.zero_mask
#print axioms PlanarTiling.IntegerLevel.zero_window
#print axioms PlanarTiling.IntegerLevel.flat_zero
#print axioms PlanarTiling.IntegerLevel.mask_add
#print axioms PlanarTiling.IntegerLevel.flat_add
#print axioms PlanarTiling.IntegerLevel.window_add
#print axioms PlanarTiling.IntegerLevel.mask_diff
#print axioms PlanarTiling.IntegerLevel.flat_diff
#print axioms PlanarTiling.IntegerLevel.window_diff
#print axioms PlanarTiling.IntegerLevel.step
#print axioms PlanarTiling.IntegerLevel.reduce_mask
#print axioms PlanarTiling.IntegerLevel.mask_append
#print axioms PlanarTiling.IntegerLevel.mask_range
#print axioms PlanarTiling.IntegerLevel.mask_rounds
#print axioms PlanarTiling.IntegerLevel.mask_perm
#print axioms PlanarTiling.IntegerLevel.slide
#print axioms PlanarTiling.IntegerLevel.multiples
#print axioms PlanarTiling.IntegerLevel.periodic_mask
#print axioms PlanarTiling.IntegerLevel.window_const
#print axioms PlanarTiling.IntegerLevel.level_dvd
#print axioms PlanarTiling.IntegerLevel.divSix
-- PlanarTiling/Masks.lean
#print axioms PlanarTiling.Masks.parameters
#print axioms PlanarTiling.Masks.blocks_length
#print axioms PlanarTiling.Masks.blocks_mem
#print axioms PlanarTiling.Masks.blocks_nodup
#print axioms PlanarTiling.Masks.blocks_mod
#print axioms PlanarTiling.Masks.enc₀_digits
#print axioms PlanarTiling.Masks.raw₁_digits
#print axioms PlanarTiling.Masks.bounds₀
#print axioms PlanarTiling.Masks.bounds₁
#print axioms PlanarTiling.Masks.normalize
#print axioms PlanarTiling.Masks.both_nodup
#print axioms PlanarTiling.Masks.counts
#print axioms PlanarTiling.Masks.mem₀
#print axioms PlanarTiling.Masks.mem₁
#print axioms PlanarTiling.Masks.integerLevel
-- PlanarTiling/Matched.lean
#print axioms PlanarTiling.Construction.layer_eq
#print axioms PlanarTiling.Construction.partner_eq
#print axioms PlanarTiling.Construction.rel_eq
#print axioms PlanarTiling.Construction.second_iff
#print axioms PlanarTiling.Construction.second_place
#print axioms PlanarTiling.Construction.second_only
#print axioms PlanarTiling.Construction.second_exists
#print axioms PlanarTiling.Construction.horizontal_of_pairs
#print axioms PlanarTiling.Construction.covers_of_lemma51
-- PlanarTiling/Obstruction.lean
#print axioms PlanarTiling.cell_crt
#print axioms PlanarTiling.cell_prime_crt
#print axioms PlanarTiling.last_column
#print axioms PlanarTiling.col_le
#print axioms PlanarTiling.level_of_orbit
#print axioms PlanarTiling.extreme_rate
#print axioms PlanarTiling.label_unique
#print axioms PlanarTiling.period_of_jump
#print axioms PlanarTiling.last_pair
#print axioms PlanarTiling.forbidden_period
#print axioms PlanarTiling.period_contradiction
#print axioms PlanarTiling.no_full_of_reduction
-- PlanarTiling/Pairs.lean
#print axioms PlanarTiling.Construction.make_pairs
-- PlanarTiling/Plane.lean
#print axioms PlanarTiling.Period.add
#print axioms PlanarTiling.Period.neg
#print axioms PlanarTiling.Period.int_mul
#print axioms PlanarTiling.full_iff_lattice
#print axioms PlanarTiling.Presentation.full_rank
#print axioms PlanarTiling.Presentation.common
#print axioms PlanarTiling.Presentation.nonzero
#print axioms PlanarTiling.Presentation.Realizes.hasPeriod
#print axioms PlanarTiling.A_implies_209
#print axioms PlanarTiling.B_refutes_184
#print axioms PlanarTiling.greatest_rank_exists
#print axioms PlanarTiling.sharp_identity
-- PlanarTiling/Rank.lean
#print axioms PlanarTiling.span_of_full
#print axioms PlanarTiling.parallel
#print axioms PlanarTiling.periodRank_eq_finrank
-- PlanarTiling/Reading.lean
#print axioms PlanarTiling.Reading.constants
#print axioms PlanarTiling.Reading.layer_range
#print axioms PlanarTiling.Reading.crt_lift
#print axioms PlanarTiling.Reading.oriented
#print axioms PlanarTiling.Reading.read_layer
#print axioms PlanarTiling.Reading.read_match
#print axioms PlanarTiling.Reading.two_readings
-- PlanarTiling/Rectangles.lean
#print axioms PlanarTiling.Quadratic.rat
#print axioms PlanarTiling.Quadratic.nat
#print axioms PlanarTiling.Quadratic.add
#print axioms PlanarTiling.q_alpha
#print axioms PlanarTiling.q_shift
#print axioms PlanarTiling.q_x
#print axioms PlanarTiling.q_y
#print axioms PlanarTiling.rectangle_union_of_family
#print axioms PlanarTiling.star_rectangles
-- PlanarTiling/Rows.lean
#print axioms PlanarTiling.Construction.F_congr
#print axioms PlanarTiling.Construction.P_congr
#print axioms PlanarTiling.Construction.A_congr
#print axioms PlanarTiling.Construction.col_iff
#print axioms PlanarTiling.Construction.column_unique
#print axioms PlanarTiling.Construction.get_column
#print axioms PlanarTiling.Construction.digit_iff
#print axioms PlanarTiling.Construction.first_iff
#print axioms PlanarTiling.Construction.first_only
#print axioms PlanarTiling.Construction.first_exists
-- PlanarTiling/Separation.lean
#print axioms PlanarTiling.Separation.pair_zero
#print axioms PlanarTiling.Separation.fiber_zero
#print axioms PlanarTiling.Separation.scalar_zero
-- PlanarTiling/TwoLattices.lean
#print axioms PlanarTiling.Presentation.stable
#print axioms PlanarTiling.Presentation.shared_period
#print axioms PlanarTiling.Presentation.two_of_not_full
-- PlanarTiling/Vertical.lean
#print axioms PlanarTiling.Construction.shift_floor
#print axioms PlanarTiling.Construction.height_window
#print axioms PlanarTiling.Construction.solve_digits
#print axioms PlanarTiling.Construction.turn_sub
#print axioms PlanarTiling.Construction.section_q
#print axioms PlanarTiling.Construction.unique_vertical
#print axioms PlanarTiling.Construction.height_residue
-- PlanarTiling/Slots.lean
#print axioms PlanarTiling.Slots.Plan.left
#print axioms PlanarTiling.Slots.Plan.uniqueLeft
#print axioms PlanarTiling.Slots.Plan.uniqueRight
#print axioms PlanarTiling.Slots.Right.plan
#print axioms PlanarTiling.Slots.Left.plan
-- PlanarTiling/Digits.lean
#print axioms PlanarTiling.Slots.high2
#print axioms PlanarTiling.Slots.high3
#print axioms PlanarTiling.Slots.high5
#print axioms PlanarTiling.Slots.high7
#print axioms PlanarTiling.Slots.lowDigit
#print axioms PlanarTiling.Slots.crt
-- PlanarTiling/Tickets.lean
#print axioms PlanarTiling.Slots.Ticket.box
#print axioms PlanarTiling.Slots.Ticket.eqn
#print axioms PlanarTiling.Slots.Ticket.bound
#print axioms PlanarTiling.Slots.Ticket.zRange
#print axioms PlanarTiling.Slots.Ticket.sRange
#print axioms PlanarTiling.Slots.Ticket.digits
#print axioms PlanarTiling.Slots.Ticket.hitZero
#print axioms PlanarTiling.Slots.Ticket.hitOne
-- PlanarTiling/ReadZero.lean
#print axioms PlanarTiling.Slots.Ticket.zeroFiber
#print axioms PlanarTiling.Slots.Ticket.otherFiber
#print axioms PlanarTiling.Slots.Ticket.zeroOutside
#print axioms PlanarTiling.Slots.Ticket.slot_eq
#print axioms PlanarTiling.Slots.Ticket.zeroUnique
#print axioms PlanarTiling.Slots.Ticket.slot_decomp
#print axioms PlanarTiling.Slots.Ticket.parity
#print axioms PlanarTiling.Slots.Ticket.zeroExists
-- PlanarTiling/ReadOne.lean
#print axioms PlanarTiling.Slots.Ticket.oneUnique
#print axioms PlanarTiling.Slots.Ticket.oneOutside
#print axioms PlanarTiling.Slots.Ticket.oneExists
-- PlanarTiling/Partial.lean
#print axioms PlanarTiling.Construction.mask_code
#print axioms PlanarTiling.Construction.can_place
#print axioms PlanarTiling.Construction.only_ticket
#print axioms PlanarTiling.Construction.family_iff
#print axioms PlanarTiling.Construction.code_congr
#print axioms PlanarTiling.Construction.partial_family
#print axioms PlanarTiling.Construction.lemma51
-- PlanarTiling/CornerAlgebra.lean
#print axioms PlanarTiling.Corner.square_zero
#print axioms PlanarTiling.Corner.part_at
#print axioms PlanarTiling.Corner.at_sum
#print axioms PlanarTiling.Corner.sum_part
#print axioms PlanarTiling.Corner.off
#print axioms PlanarTiling.Corner.separate
-- PlanarTiling/Example.lean
#print axioms PlanarTiling.Construction.sqrt_two_times_int
#print axioms PlanarTiling.Construction.beta_times_int
#print axioms PlanarTiling.Construction.first_active
#print axioms PlanarTiling.Construction.mark
#print axioms PlanarTiling.Construction.vertical_shift
#print axioms PlanarTiling.Construction.all_vertical
#print axioms PlanarTiling.Construction.matched_not_full
#print axioms PlanarTiling.Construction.rank_one_example
-- PlanarTiling/Local.lean
#print axioms PlanarTiling.plane_translate
#print axioms PlanarTiling.tile_disjoint
#print axioms PlanarTiling.centers_finite
-- PlanarTiling/Pointwise.lean
#print axioms PlanarTiling.one_sided
#print axioms PlanarTiling.stable_interval
#print axioms PlanarTiling.stable_translate
#print axioms PlanarTiling.at_every_point
-- PlanarTiling/Fundamental.lean
#print axioms PlanarTiling.domain_bdd
#print axioms PlanarTiling.frame_coords
#print axioms PlanarTiling.coords_frame
#print axioms PlanarTiling.shift_frame
#print axioms PlanarTiling.domain_unique
#print axioms PlanarTiling.domain_rep
#print axioms PlanarTiling.full_realizes
#print axioms PlanarTiling.implication_184_209
-- PlanarTiling/Mixed.lean
#print axioms PlanarTiling.Mixed.bit_yes
#print axioms PlanarTiling.Mixed.bit_no
#print axioms PlanarTiling.Mixed.bit_and
#print axioms PlanarTiling.Mixed.step
#print axioms PlanarTiling.Mixed.split_interval
#print axioms PlanarTiling.Mixed.interval
#print axioms PlanarTiling.Mixed.rectangle
#print axioms PlanarTiling.Mixed.delta_sum
#print axioms PlanarTiling.Mixed.sum_corners
-- PlanarTiling/Balance.lean
#print axioms PlanarTiling.Mixed.balance
-- PlanarTiling/StarCorners.lean
#print axioms PlanarTiling.rect_sizes
#print axioms PlanarTiling.rect_slab
#print axioms PlanarTiling.rect_unique
#print axioms PlanarTiling.rect_exists
#print axioms PlanarTiling.rect_partition
#print axioms PlanarTiling.star_corners
-- PlanarTiling/Quotient.lean
#print axioms PlanarTiling.Corner.lattice_period
#print axioms PlanarTiling.Corner.projected_finite
#print axioms PlanarTiling.Corner.atomic_at
#print axioms PlanarTiling.Corner.translated
#print axioms PlanarTiling.Corner.four_eval
#print axioms PlanarTiling.Corner.projected_balance
#print axioms PlanarTiling.Corner.separated_corners
#print axioms PlanarTiling.Corner.pair_period
-- PlanarTiling/Weights.lean
#print axioms PlanarTiling.Corner.mass_single
#print axioms PlanarTiling.Corner.test_single
#print axioms PlanarTiling.Corner.atomic_sum
#print axioms PlanarTiling.Corner.mass_atomic
#print axioms PlanarTiling.Corner.expand
#print axioms PlanarTiling.Corner.test_part
#print axioms PlanarTiling.Corner.annihilated_test
#print axioms PlanarTiling.Corner.descend
#print axioms PlanarTiling.Corner.test_four
#print axioms PlanarTiling.Corner.test_corners
-- PlanarTiling/Columns.lean
#print axioms PlanarTiling.cardCol
#print axioms PlanarTiling.Col.mem
#print axioms PlanarTiling.Col.le
#print axioms PlanarTiling.byColumn
#print axioms PlanarTiling.heightSum
#print axioms PlanarTiling.column_heights
#print axioms PlanarTiling.first_strict
#print axioms PlanarTiling.sum_len
-- PlanarTiling/Moments.lean
#print axioms PlanarTiling.Corner.graph_at
#print axioms PlanarTiling.Corner.onCol_def
#print axioms PlanarTiling.Corner.second_col
#print axioms PlanarTiling.Corner.second_sum
#print axioms PlanarTiling.Corner.square_moment
#print axioms PlanarTiling.Corner.nat_zero
#print axioms PlanarTiling.Corner.third_col
#print axioms PlanarTiling.Corner.third_sign
#print axioms PlanarTiling.Corner.cubic_moment
#print axioms PlanarTiling.Corner.graph_labels
-- PlanarTiling/Graph.lean
#print axioms PlanarTiling.Corner.alpha_ne_rat
#print axioms PlanarTiling.Corner.projection_not_injective
#print axioms PlanarTiling.Corner.dependence
#print axioms PlanarTiling.Corner.vertical_lattice_of_labels
#print axioms PlanarTiling.Corner.vertical_lattice
#print axioms PlanarTiling.Corner.vertical_of_full
-- PlanarTiling/Changes.lean
#print axioms PlanarTiling.Intervals.ends
#print axioms PlanarTiling.Intervals.point_eval
#print axioms PlanarTiling.Intervals.eval_pair
#print axioms PlanarTiling.Intervals.test_ends
-- PlanarTiling/Labels.lean
#print axioms PlanarTiling.Corner.cut_function
#print axioms PlanarTiling.Corner.kill_rat
#print axioms PlanarTiling.Corner.beta_ne_zero_label
#print axioms PlanarTiling.Corner.height_label
#print axioms PlanarTiling.Corner.horizontal_axis_label
#print axioms PlanarTiling.Corner.edge_axis_label
-- PlanarTiling/Fold.lean
#print axioms PlanarTiling.Intervals.clip_mono
#print axioms PlanarTiling.Intervals.clipped_count
#print axioms PlanarTiling.Intervals.clip_value
#print axioms PlanarTiling.Intervals.folded_test
#print axioms PlanarTiling.Intervals.folded_length
-- PlanarTiling/Delone.lean
#print axioms PlanarTiling.uniform_gap
#print axioms PlanarTiling.relative_dense
-- PlanarTiling/Averages.lean
#print axioms PlanarTiling.cross_at_good_point
#print axioms PlanarTiling.cross_of_averages
-- PlanarTiling/Cell.lean
#print axioms PlanarTiling.Cycle.wrap_in
#print axioms PlanarTiling.Cycle.wrap_shift
#print axioms PlanarTiling.Cycle.wrap_id
#print axioms PlanarTiling.Cycle.wrap_add
#print axioms PlanarTiling.Cycle.side_exists
#print axioms PlanarTiling.Cycle.side_unique
#print axioms PlanarTiling.Cycle.large_horizontal
#print axioms PlanarTiling.Cycle.make_cell
#print axioms PlanarTiling.Cycle.Cell.hpos
#print axioms PlanarTiling.Cycle.Cell.dpos
#print axioms PlanarTiling.Cycle.Cell.rep
#print axioms PlanarTiling.Cycle.Cell.wrap_mem
#print axioms PlanarTiling.Cycle.Cell.shift_mem
#print axioms PlanarTiling.Cycle.Cell.down_mem
-- PlanarTiling/Copies.lean
#print axioms PlanarTiling.Cycle.Cell.Y_in
#print axioms PlanarTiling.Cycle.Cell.copy_mem
#print axioms PlanarTiling.Cycle.Cell.undo
#print axioms PlanarTiling.Cycle.Cell.copy_unique
#print axioms PlanarTiling.Cycle.Cell.copy_exists
#print axioms PlanarTiling.Cycle.Cell.star_bound
#print axioms PlanarTiling.Cycle.Cell.covering_copy
-- PlanarTiling/CountRect.lean
#print axioms PlanarTiling.Cycle.Cell.exactly_one
#print axioms PlanarTiling.Cycle.Cell.sum_hits
#print axioms PlanarTiling.Cycle.Cell.v_bounds
#print axioms PlanarTiling.Cycle.Cell.v_two
#print axioms PlanarTiling.Cycle.Cell.vertical_count
#print axioms PlanarTiling.Cycle.Cell.vertical_total
-- PlanarTiling/CountCols.lean
#print axioms PlanarTiling.Cycle.sum_lanes
#print axioms PlanarTiling.Cycle.lane_bounds
#print axioms PlanarTiling.Cycle.Cell.strip_bounds
#print axioms PlanarTiling.Cycle.Cell.one_height
#print axioms PlanarTiling.Cycle.Cell.sum_height
#print axioms PlanarTiling.Cycle.Cell.vertical_integer
#print axioms PlanarTiling.Cycle.Cell.both_short
#print axioms PlanarTiling.Cycle.Cell.total_eq
#print axioms PlanarTiling.Cycle.Cell.level_eq
#print axioms PlanarTiling.Cycle.Cell.constant_count
-- PlanarTiling/Cut.lean
#print axioms PlanarTiling.Corner.phase_single
#print axioms PlanarTiling.Corner.phase_atom
#print axioms PlanarTiling.Corner.edge_image
#print axioms PlanarTiling.Corner.cut_col
#print axioms PlanarTiling.Corner.cut_restriction
-- PlanarTiling/Edges.lean
#print axioms PlanarTiling.Corner.both_ends
#print axioms PlanarTiling.Corner.phase_cut
#print axioms PlanarTiling.Corner.cut_eval
#print axioms PlanarTiling.Corner.edge_of_labels
-- PlanarTiling/Step.lean
#print axioms PlanarTiling.Cycle.Cell.lane_lengths
#print axioms PlanarTiling.Cycle.Cell.area_identity
#print axioms PlanarTiling.Cycle.Cell.horizontal_rat
#print axioms PlanarTiling.Cycle.Cell.exists_label
#print axioms PlanarTiling.Cycle.Cell.edge_data
-- PlanarTiling/Circle.lean
#print axioms PlanarTiling.Cycle.pt_add
#print axioms PlanarTiling.Cycle.pt_period
#print axioms PlanarTiling.Cycle.circle_label
#print axioms PlanarTiling.Cycle.arc_restrict
#print axioms PlanarTiling.Cycle.Cell.arc_balance
#print axioms PlanarTiling.Cycle.Cell.same_cut
-- PlanarTiling/Arcs.lean
#print axioms PlanarTiling.Cycle.visit_period
#print axioms PlanarTiling.Cycle.visit_base
#print axioms PlanarTiling.Cycle.visit_split
#print axioms PlanarTiling.Cycle.step_formula
#print axioms PlanarTiling.Cycle.visit_eq
#print axioms PlanarTiling.Cycle.read_pt
#print axioms PlanarTiling.Cycle.Cell.read_mask
#print axioms PlanarTiling.Cycle.Cell.sample_eq
-- PlanarTiling/TemplateCount.lean
#print axioms PlanarTiling.Cycle.mask_sum
#print axioms PlanarTiling.Cycle.mask_columns
#print axioms PlanarTiling.Cycle.Cell.portions
#print axioms PlanarTiling.Cycle.Cell.portion_eq
#print axioms PlanarTiling.Cycle.Cell.spliced
#print axioms PlanarTiling.Cycle.Cell.portion_swap
#print axioms PlanarTiling.Cycle.Cell.full_inside
#print axioms PlanarTiling.Cycle.Cell.full_count
#print axioms PlanarTiling.Cycle.Cell.on_orbit
-- PlanarTiling/Sharp.lean
#print axioms PlanarTiling.mask_sub
#print axioms PlanarTiling.large_vertical
#print axioms PlanarTiling.cell_of_full
#print axioms PlanarTiling.orbits_of_full
#print axioms PlanarTiling.edges_of_full
#print axioms PlanarTiling.star_reduction
#print axioms PlanarTiling.star_no_full
#print axioms PlanarTiling.star_sharp
#print axioms PlanarTiling.theoremB
#print axioms PlanarTiling.not_problem184
#print axioms PlanarTiling.star_best
-- PlanarTiling/Orbit.lean
#print axioms PlanarTiling.Orbit.thin
#print axioms PlanarTiling.Orbit.finite_orbit
#print axioms PlanarTiling.Orbit.stable_step
#print axioms PlanarTiling.Orbit.syndetic_zeros
#print axioms PlanarTiling.Orbit.realization
-- PlanarTiling/Operator.lean
#print axioms PlanarTiling.Shift.act_single
#print axioms PlanarTiling.Shift.act_zero
#print axioms PlanarTiling.Shift.act_one
#print axioms PlanarTiling.Shift.act_add
#print axioms PlanarTiling.Shift.act_sub
#print axioms PlanarTiling.Shift.act_sum
#print axioms PlanarTiling.Shift.act_mul_single
#print axioms PlanarTiling.Shift.act_mul
#print axioms PlanarTiling.Shift.act_zero_function
#print axioms PlanarTiling.Shift.annihilator
#print axioms PlanarTiling.Shift.char_ring
-- PlanarTiling/Rationalize.lean
#print axioms PlanarTiling.Rationalize.rat_mem
#print axioms PlanarTiling.Rationalize.common_den
#print axioms PlanarTiling.Rationalize.residue_eq_zero
#print axioms PlanarTiling.Rationalize.residue_delta
#print axioms PlanarTiling.Rationalize.increments
#print axioms PlanarTiling.Rationalize.floor_scale
#print axioms PlanarTiling.Rationalize.ray
#print axioms PlanarTiling.Rationalize.line_integer
#print axioms PlanarTiling.Rationalize.improve
#print axioms PlanarTiling.Rationalize.rational_point
#print axioms PlanarTiling.Rationalize.grid_point
-- PlanarTiling/Dilate.lean
#print axioms PlanarTiling.Dilate.end_frobenius
#print axioms PlanarTiling.Dilate.fermat
#print axioms PlanarTiling.Dilate.commute_block
#print axioms PlanarTiling.Dilate.power_block
#print axioms PlanarTiling.Dilate.sum_blocks
#print axioms PlanarTiling.Dilate.block_identity
#print axioms PlanarTiling.Dilate.exchange
#print axioms PlanarTiling.Dilate.preserve
#print axioms PlanarTiling.Dilate.shift_add
#print axioms PlanarTiling.Dilate.shift_power
#print axioms PlanarTiling.Dilate.shift_comm
#print axioms PlanarTiling.Dilate.op_comm
#print axioms PlanarTiling.Dilate.op_prime
#print axioms PlanarTiling.Dilate.op_count
#print axioms PlanarTiling.Dilate.count_le
#print axioms PlanarTiling.Dilate.reduce_eq
#print axioms PlanarTiling.Dilate.size_bound
#print axioms PlanarTiling.Dilate.prime_step
#print axioms PlanarTiling.Dilate.composite_step
#print axioms PlanarTiling.Dilate.progression_step
-- PlanarTiling/Saturation.lean
#print axioms PlanarTiling.countable_generated
#print axioms PlanarTiling.ae_orbit
#print axioms PlanarTiling.Dilate.restrict_count
#print axioms PlanarTiling.Dilate.progression_ae
-- PlanarTiling/Stability.lean
#print axioms PlanarTiling.loss_tendsto
#print axioms PlanarTiling.compact_test
#print axioms PlanarTiling.finite_test
-- PlanarTiling/Patterns.lean
#print axioms PlanarTiling.pattern_meas
#print axioms PlanarTiling.finite_law
#print axioms PlanarTiling.local_to_global
-- PlanarTiling/Indexed.lean
#print axioms PlanarTiling.indexed_of_covers
#print axioms PlanarTiling.Indexed.injective
#print axioms PlanarTiling.Indexed.covers
#print axioms PlanarTiling.Indexed.reindex
#print axioms PlanarTiling.Indexed.no_overlap
#print axioms PlanarTiling.indexed_limit
-- PlanarTiling/Rates.lean
#print axioms PlanarTiling.Rates.det_v
#print axioms PlanarTiling.Rates.node_add
#print axioms PlanarTiling.Rates.node_sub
#print axioms PlanarTiling.Rates.layer_mem
#print axioms PlanarTiling.Rates.strip_mem
#print axioms PlanarTiling.Rates.layer_meas
#print axioms PlanarTiling.Rates.strip_meas
#print axioms PlanarTiling.Rates.at_label
#print axioms PlanarTiling.Rates.select_of_indexed
#print axioms PlanarTiling.Rates.within
#print axioms PlanarTiling.Rates.reassemble
-- PlanarTiling/RateClasses.lean
#print axioms PlanarTiling.Rates.rational_retraction
#print axioms PlanarTiling.Rates.normalize
#print axioms PlanarTiling.Rates.castIndex_bijective
#print axioms PlanarTiling.Rates.classify
-- PlanarTiling/VerticalStrips.lean
#print axioms PlanarTiling.Rates.steps_dense
#print axioms PlanarTiling.Rates.distinct_strips
#print axioms PlanarTiling.Rates.aligned_strips
#print axioms PlanarTiling.Rates.separated_strips
#print axioms PlanarTiling.Rates.invariant_strips
-- PlanarTiling/StripCount.lean
#print axioms PlanarTiling.line_capacity
#print axioms PlanarTiling.Rates.bit_le
#print axioms PlanarTiling.Rates.bit_unique
#print axioms PlanarTiling.Rates.select_count
#print axioms PlanarTiling.Rates.strip_count
#print axioms PlanarTiling.Rates.count_card
-- PlanarTiling/CrossWindow.lean
#print axioms PlanarTiling.Rates.abscissa_continuous
#print axioms PlanarTiling.Rates.abscissa_u
#print axioms PlanarTiling.Rates.abscissa_v
#print axioms PlanarTiling.Rates.abscissa_node
#print axioms PlanarTiling.Rates.level_bound
#print axioms PlanarTiling.Rates.swap_match
-- PlanarTiling/MatchStrips.lean
#print axioms PlanarTiling.Rates.match_le
#print axioms PlanarTiling.Rates.match_ae
#print axioms PlanarTiling.Rates.balance
-- PlanarTiling/Offsets.lean
#print axioms PlanarTiling.Rates.offset_continuous
#print axioms PlanarTiling.Rates.valid_nonempty
#print axioms PlanarTiling.Rates.valid_closed
#print axioms PlanarTiling.Rates.offset_change
#print axioms PlanarTiling.Rates.valid_progression
#print axioms PlanarTiling.Rates.grid_offsets
-- PlanarTiling/IntegerModel.lean
#print axioms PlanarTiling.scaled_frame
#print axioms PlanarTiling.Rates.sitesAt_stable
#print axioms PlanarTiling.Rates.encoded
#print axioms PlanarTiling.Rates.model_of_grid
#print axioms PlanarTiling.Rates.integer_of_indexed
#print axioms PlanarTiling.integer_of_presentation
#print axioms PlanarTiling.proposition13_of_A
-- PlanarTiling/SingleRate.lean
#print axioms PlanarTiling.shear_add
#print axioms PlanarTiling.independent_image
#print axioms PlanarTiling.IntegerModel.one_full
#print axioms PlanarTiling.one_of_full
#print axioms PlanarTiling.one_rate_iff
-- PlanarTiling/StarRates.lean
#print axioms PlanarTiling.D_beta_irrational
#print axioms PlanarTiling.active_stable
#print axioms PlanarTiling.star_scale
#print axioms PlanarTiling.star_model_realizes
#print axioms PlanarTiling.star_two_rates
-- PlanarTiling/Frobenius.lean
#print axioms PlanarTiling.Shift.mask_apply
#print axioms PlanarTiling.Shift.prime_identity
#print axioms PlanarTiling.Shift.mask_mod
#print axioms PlanarTiling.Shift.mask_bound
#print axioms PlanarTiling.Shift.small_lift
#print axioms PlanarTiling.Shift.prime_step
#print axioms PlanarTiling.Shift.composite_step
#print axioms PlanarTiling.Shift.progression
-- PlanarTiling/Differences.lean
#print axioms PlanarTiling.Shift.delta_apply
#print axioms PlanarTiling.Shift.act_scale
#print axioms PlanarTiling.Shift.eliminate
#print axioms PlanarTiling.Shift.product_of_progression
#print axioms PlanarTiling.Shift.product_of_mask
-- PlanarTiling/Extreme.lean
#print axioms PlanarTiling.Shift.projection
#print axioms PlanarTiling.Shift.as_mask
#print axioms PlanarTiling.Shift.as_sum
#print axioms PlanarTiling.Shift.first_term
#print axioms PlanarTiling.Shift.free_translate
-- PlanarTiling/Relations.lean
#print axioms PlanarTiling.Shift.distribute
#print axioms PlanarTiling.Shift.act_finite_sum
#print axioms PlanarTiling.Shift.act_product
#print axioms PlanarTiling.Shift.act_minus
#print axioms PlanarTiling.Shift.act_vanish
#print axioms PlanarTiling.Shift.act_null
#print axioms PlanarTiling.Shift.drop_column
#print axioms PlanarTiling.Shift.extend
#print axioms PlanarTiling.Shift.replacement
-- PlanarTiling/Substitute.lean
#print axioms PlanarTiling.Shift.Preserves.sum
#print axioms PlanarTiling.Shift.Preserves.zero_sum
#print axioms PlanarTiling.Shift.Preserves.total
#print axioms PlanarTiling.Shift.polynomial_product
-- PlanarTiling/Recombine.lean
#print axioms PlanarTiling.Shift.global_sum
#print axioms PlanarTiling.Shift.recombine
-- PlanarTiling/Complexity.lean
#print axioms PlanarTiling.LocFinite.mono
#print axioms PlanarTiling.LocFinite.union
#print axioms PlanarTiling.LocFinite.countable
#print axioms PlanarTiling.FLC.mono
#print axioms PlanarTiling.FLC.localfinite
#print axioms PlanarTiling.LocFinite.add_finite
#print axioms PlanarTiling.FLC.add_finite
#print axioms PlanarTiling.FLC.translate
#print axioms PlanarTiling.Covers.locFinite
-- PlanarTiling/Ownership.lean
#print axioms PlanarTiling.Shift.make_window
#print axioms PlanarTiling.Shift.Window.cell_iff
#print axioms PlanarTiling.Shift.Window.hit_finite
#print axioms PlanarTiling.Shift.Window.owner
#print axioms PlanarTiling.Shift.Window.patch_in
-- PlanarTiling/Localize.lean
#print axioms PlanarTiling.Shift.Window.restrict_cell
#print axioms PlanarTiling.Shift.Window.value_part
#print axioms PlanarTiling.Shift.Window.recover
#print axioms PlanarTiling.Shift.Window.annihilating_mask
#print axioms PlanarTiling.Shift.localization
-- PlanarTiling/Signed.lean
#print axioms PlanarTiling.Shift.lamp_on
#print axioms PlanarTiling.Shift.lamp_off
#print axioms PlanarTiling.Shift.lamp_support
#print axioms PlanarTiling.Shift.lamp_bound
#print axioms PlanarTiling.Shift.orbit_slice
#print axioms PlanarTiling.Shift.signed_annihilator
#print axioms PlanarTiling.Shift.signed_differences
-- PlanarTiling/Convolution.lean
#print axioms PlanarTiling.multiplicity_one
#print axioms PlanarTiling.covers_iff_sum
#print axioms PlanarTiling.Shift.conv_finite
#print axioms PlanarTiling.Shift.conv_sub
#print axioms PlanarTiling.Shift.conv_shift
#print axioms PlanarTiling.Shift.conv_one
#print axioms PlanarTiling.Shift.support_shift
#print axioms PlanarTiling.Shift.delta_finite
#print axioms PlanarTiling.Shift.conv_delta
-- PlanarTiling/Products.lean
#print axioms PlanarTiling.Shift.delta_bound
#print axioms PlanarTiling.Shift.push_delta
#print axioms PlanarTiling.Shift.differences_of_periodic
#print axioms PlanarTiling.Shift.product_of_tiling
#print axioms PlanarTiling.Shift.product_of_target
#print axioms PlanarTiling.Shift.periodic_of_single
-- PlanarTiling/Directional.lean
#print axioms PlanarTiling.Shift.invariant_iff
#print axioms PlanarTiling.Shift.Invariant.add
#print axioms PlanarTiling.Shift.Invariant.neg
#print axioms PlanarTiling.Shift.Invariant.zsmul
#print axioms PlanarTiling.Shift.Invariant.period
#print axioms PlanarTiling.Shift.Invariant.progression
#print axioms PlanarTiling.Shift.Limited.act
#print axioms PlanarTiling.Shift.square_period
#print axioms PlanarTiling.Shift.common_collapse
-- PlanarTiling/Progressions.lean
#print axioms PlanarTiling.Shift.common_multiple
#print axioms PlanarTiling.Shift.lines_period
#print axioms PlanarTiling.Shift.strips_subset
#print axioms PlanarTiling.Shift.line_cover
-- PlanarTiling/Shortest.lean
#print axioms PlanarTiling.Shift.minimize
#print axioms PlanarTiling.Shift.piece_empty
#print axioms PlanarTiling.Shift.piece_erase
#print axioms PlanarTiling.Shift.piece_insert
#print axioms PlanarTiling.Shift.pool_finite
#print axioms PlanarTiling.Shift.Shortest.nonempty
#print axioms PlanarTiling.Shift.Shortest.erase_ne
#print axioms PlanarTiling.Shift.Shortest.invariant
#print axioms PlanarTiling.Shift.Shortest.full_line
-- PlanarTiling/Independent.lean
#print axioms PlanarTiling.Shift.replace_factor
#print axioms PlanarTiling.Shift.Shortest.independent
#print axioms PlanarTiling.Shift.Shortest.cover
#print axioms PlanarTiling.Shift.Shortest.on_lines
-- PlanarTiling/CompareLattices.lean
#print axioms PlanarTiling.Shift.lat_first
#print axioms PlanarTiling.Shift.lat_second
#print axioms PlanarTiling.Shift.lat_mono
#print axioms PlanarTiling.Shift.CosetCover.mono
#print axioms PlanarTiling.Shift.CosetCover.enlarge
#print axioms PlanarTiling.Shift.transverse_collision
#print axioms PlanarTiling.Shift.compare_covers
-- PlanarTiling/ClearSteps.lean
#print axioms PlanarTiling.Shift.clear_steps
#print axioms PlanarTiling.Shift.Shortest.lattice_steps
-- PlanarTiling/Occupied.lean
#print axioms PlanarTiling.Shift.progression_in_coset
#print axioms PlanarTiling.Shift.occupied_line
#print axioms PlanarTiling.Shift.collect_cosets
-- PlanarTiling/Dichotomy.lean
#print axioms PlanarTiling.Shift.Shortest.dichotomy
-- PlanarTiling/Patches.lean
#print axioms PlanarTiling.Shift.eventually_constant
#print axioms PlanarTiling.Shift.pointwise_to_patches
#print axioms PlanarTiling.Shift.compact_patches
#print axioms PlanarTiling.Shift.pointed_compact
#print axioms PlanarTiling.Shift.AgreeLimit.point
#print axioms PlanarTiling.Shift.AgreeLimit.local
-- PlanarTiling/Recurrence.lean
#print axioms PlanarTiling.Shift.dense_of_tiling
#print axioms PlanarTiling.Shift.DenseSites.nonempty
#print axioms PlanarTiling.Shift.det_surj
#print axioms PlanarTiling.Shift.DenseSites.wide
#print axioms PlanarTiling.Shift.empty_windows
#print axioms PlanarTiling.Shift.copy_zero
#print axioms PlanarTiling.Shift.LocalCopy.of_zero
#print axioms PlanarTiling.Shift.MinimalHull.dense
-- PlanarTiling/CopiesOfFactors.lean
#print axioms PlanarTiling.Shift.PointedCopy.local
#print axioms PlanarTiling.Shift.PointedCopy.nonzero
#print axioms PlanarTiling.Shift.LocalCopy.finite
#print axioms PlanarTiling.Shift.LocalCopy.bounded
#print axioms PlanarTiling.Shift.move_act
#print axioms PlanarTiling.Shift.act_congr_local
#print axioms PlanarTiling.Shift.LocalCopy.act_zero
#print axioms PlanarTiling.Shift.AgreeLimit.operator
-- PlanarTiling/MinimalFactors.lean
#print axioms PlanarTiling.Shift.vanish_limit
#print axioms PlanarTiling.Shift.MinimalHull.factor_dense
#print axioms PlanarTiling.Shift.minimal_dichotomy
#print axioms PlanarTiling.Shift.family_dichotomy
-- PlanarTiling/PatchHull.lean
#print axioms PlanarTiling.Shift.LocalCopy.refl
#print axioms PlanarTiling.Shift.LocalCopy.trans
#print axioms PlanarTiling.Shift.LocalCopy.dense
#print axioms PlanarTiling.Shift.mem_patchHull
#print axioms PlanarTiling.Shift.minimalHull_iff
#print axioms PlanarTiling.Shift.structured_copy
-- PlanarTiling/AnchorClasses.lean
#print axioms PlanarTiling.Shift.all_residues
#print axioms PlanarTiling.Shift.Along.local
#print axioms PlanarTiling.Shift.Along.residues
#print axioms PlanarTiling.Shift.LocalCopy.aligned
#print axioms PlanarTiling.Shift.move_zero
#print axioms PlanarTiling.Shift.Structured.move_by
#print axioms PlanarTiling.Shift.structured_along
-- PlanarTiling/Targets.lean
#print axioms PlanarTiling.Shift.lamp_binary
#print axioms PlanarTiling.Shift.Binary.lamp_eq
#print axioms PlanarTiling.Shift.Binary.limited
#print axioms PlanarTiling.Shift.LocalCopy.binary
#print axioms PlanarTiling.Shift.conv_unique
#print axioms PlanarTiling.Shift.Solves.covers
#print axioms PlanarTiling.Shift.conv_local
#print axioms PlanarTiling.Shift.Solves.moved
#print axioms PlanarTiling.Shift.Along.solves
-- PlanarTiling/Gaps.lean
#print axioms PlanarTiling.Shift.far_pair
#print axioms PlanarTiling.Shift.DenseSites.transverse
#print axioms PlanarTiling.Shift.paired_patches
-- PlanarTiling/Seams.lean
#print axioms PlanarTiling.Shift.area_self
#print axioms PlanarTiling.Shift.area_bound
#print axioms PlanarTiling.Shift.seam_window
#print axioms PlanarTiling.Shift.parallel_seams
-- PlanarTiling/StripIndex.lean
#print axioms PlanarTiling.Shift.index_iff
#print axioms PlanarTiling.Shift.roll_mem
#print axioms PlanarTiling.Shift.roll_transverse
#print axioms PlanarTiling.Shift.roll_along
#print axioms PlanarTiling.Shift.repeated_periods
#print axioms PlanarTiling.Shift.repeated_countable
#print axioms PlanarTiling.Shift.Binary.repeated
#print axioms PlanarTiling.Shift.roll_limit
-- PlanarTiling/Repeat.lean
#print axioms PlanarTiling.Shift.seam_eq
#print axioms PlanarTiling.Shift.repeat_inside
#print axioms PlanarTiling.Shift.repeat_d
#print axioms PlanarTiling.Shift.repeat_near
#print axioms PlanarTiling.Shift.repeat_local
#print axioms PlanarTiling.Shift.repeat_solves
-- PlanarTiling/SinglePeriod.lean
#print axioms PlanarTiling.Shift.repeated_locFinite
#print axioms PlanarTiling.Shift.Residues.multiple
#print axioms PlanarTiling.Shift.FullIn.full
#print axioms PlanarTiling.Shift.single_period_target
#print axioms PlanarTiling.Shift.full_of_periodic_flc
-- PlanarTiling/LatticeReduction.lean
#print axioms PlanarTiling.Shift.reduce_target
#print axioms PlanarTiling.Shift.reduce_tiling
#print axioms PlanarTiling.Shift.star_no_period_flc
#print axioms PlanarTiling.Shift.star_lattice_case
-- PlanarTiling/Backward.lean
#print axioms PlanarTiling.Shift.travel_back
#print axioms PlanarTiling.Shift.undilate
-- PlanarTiling/SeparateConfig.lean
#print axioms PlanarTiling.Shift.escape_finite
#print axioms PlanarTiling.Shift.separate_support
#print axioms PlanarTiling.Shift.separated_mask
#print axioms PlanarTiling.Shift.separate_config
-- PlanarTiling/MassTransfer.lean
#print axioms PlanarTiling.Shift.translated_finite
#print axioms PlanarTiling.Shift.complement_mass
-- PlanarTiling/FlatLabels.lean
#print axioms PlanarTiling.Shift.back_at
#print axioms PlanarTiling.Shift.reflected_atom
#print axioms PlanarTiling.Shift.reflected_corners
#print axioms PlanarTiling.Shift.finite_labels
#print axioms PlanarTiling.Shift.restrict_reflected
#print axioms PlanarTiling.Shift.reflected_mass
#print axioms PlanarTiling.Shift.test_reflected
-- PlanarTiling/VerticalVector.lean
#print axioms PlanarTiling.Shift.lattice_test
#print axioms PlanarTiling.Shift.lattice_vertical
#print axioms PlanarTiling.Shift.lattice_locFinite
#print axioms PlanarTiling.Shift.coset_saturation
-- PlanarTiling/ReturnHeight.lean
#print axioms PlanarTiling.Shift.translated_cover
#print axioms PlanarTiling.Shift.vertical_return
#print axioms PlanarTiling.Shift.star_slice_bound
-- PlanarTiling/OneSlice.lean
#print axioms PlanarTiling.Shift.Slice.mem_pts
#print axioms PlanarTiling.Shift.Slice.rep
#print axioms PlanarTiling.Shift.Slice.copy_injective
#print axioms PlanarTiling.Shift.Slice.source
#print axioms PlanarTiling.Shift.Slice.lift
#print axioms PlanarTiling.Shift.Slice.exactly_one
-- PlanarTiling/SliceTotal.lean
#print axioms PlanarTiling.Shift.Slice.bounds
#print axioms PlanarTiling.Shift.Slice.pair_eq
#print axioms PlanarTiling.Shift.Slice.total
#print axioms PlanarTiling.Shift.Slice.integer
#print axioms PlanarTiling.Shift.integer_return
-- PlanarTiling/TwoLabels.lean
#print axioms PlanarTiling.Shift.second_zero
#print axioms PlanarTiling.Shift.horizontal_flat
#print axioms PlanarTiling.Shift.oblique_flat
#print axioms PlanarTiling.Shift.cut_or_unit
-- PlanarTiling/CutPeriod.lean
#print axioms PlanarTiling.Shift.flat_cut_eval
#print axioms PlanarTiling.Shift.flat_edges
#print axioms PlanarTiling.Shift.period_from_edges
-- PlanarTiling/OuterColumn.lean
#print axioms PlanarTiling.Shift.sum_boundary
#print axioms PlanarTiling.Shift.column_phase
#print axioms PlanarTiling.Shift.endpoint_labels
#print axioms PlanarTiling.Shift.start_label
#print axioms PlanarTiling.Shift.end_label
-- PlanarTiling/OuterPeriod.lean
#print axioms PlanarTiling.Shift.start_phase
#print axioms PlanarTiling.Shift.end_phase
#print axioms PlanarTiling.Shift.period_markers
#print axioms PlanarTiling.Shift.period_start
#print axioms PlanarTiling.Shift.end_pair
#print axioms PlanarTiling.Shift.period_end
-- PlanarTiling/NoFLC.lean
#print axioms PlanarTiling.Shift.star_period_of_carrier
#print axioms PlanarTiling.Shift.star_no_carrier
#print axioms PlanarTiling.star_no_flc
-- PlanarTiling/ShortEdges.lean
#print axioms PlanarTiling.Net.step
#print axioms PlanarTiling.Net.connected
#print axioms PlanarTiling.local_edges
#print axioms PlanarTiling.Net.flc_of_edges
-- PlanarTiling/StarGraph.lean
#print axioms PlanarTiling.uniform_degree
#print axioms PlanarTiling.uniform_graph_test
#print axioms PlanarTiling.star_graph
-- PlanarTiling/Radical.lean
#print axioms PlanarTiling.Shift.reduce_mask_square
#print axioms PlanarTiling.Shift.prime_square
#print axioms PlanarTiling.Shift.mask_radical
#print axioms PlanarTiling.Shift.act_radical
-- PlanarTiling/RowOperator.lean
#print axioms PlanarTiling.Shift.Row.query
#print axioms PlanarTiling.Shift.Row.congr
#print axioms PlanarTiling.Shift.Row.band
#print axioms PlanarTiling.Shift.Row.zero_below
#print axioms PlanarTiling.Shift.act_swap
#print axioms PlanarTiling.Shift.Row.radical_below
-- PlanarTiling/RowSeries.lean
#print axioms PlanarTiling.Shift.Graded.finite_at
#print axioms PlanarTiling.Shift.Graded.commute
#print axioms PlanarTiling.Shift.Graded.actions
#print axioms PlanarTiling.Shift.Graded.reverse
#print axioms PlanarTiling.Shift.RowsCancel.reverse
#print axioms PlanarTiling.LocFinite.first_above
#print axioms PlanarTiling.LocFinite.right_gap
-- PlanarTiling/RowGap.lean
#print axioms PlanarTiling.Shift.Graded.no_first
#print axioms PlanarTiling.Shift.Graded.gap
-- PlanarTiling/RowReps.lean
#print axioms PlanarTiling.Shift.orbitRep_sub
#print axioms PlanarTiling.Shift.orbitRep_eq
#print axioms PlanarTiling.Shift.orbitRep_idem
#print axioms PlanarTiling.Shift.Invariant.congr
#print axioms PlanarTiling.Shift.area_orbit
#print axioms PlanarTiling.Shift.orbitRep_finite
#print axioms PlanarTiling.Shift.area_locFinite
-- PlanarTiling/OrbitKernel.lean
#print axioms PlanarTiling.Shift.cyclic_local
#print axioms PlanarTiling.Shift.kernel_period
#print axioms PlanarTiling.Shift.kernel_cross
#print axioms PlanarTiling.Shift.kernel_limited
-- PlanarTiling/FiberSum.lean
#print axioms PlanarTiling.Shift.fiberSum_restrict
#print axioms PlanarTiling.Shift.fiberSum_total
#print axioms PlanarTiling.Shift.rowPart_total
#print axioms PlanarTiling.Shift.rowPart_zero
#print axioms PlanarTiling.Shift.rowPart_sub
#print axioms PlanarTiling.Shift.rowPart_move
-- PlanarTiling/RowMasks.lean
#print axioms PlanarTiling.Shift.Axial.mem_centers
#print axioms PlanarTiling.Shift.Axial.masks_row
#print axioms PlanarTiling.Shift.Axial.masks_graded
#print axioms PlanarTiling.Shift.orbitTerm_sum
#print axioms PlanarTiling.Shift.orbitTerm_single
-- PlanarTiling/RowBridge.lean
#print axioms PlanarTiling.Shift.Axial.row_eq
#print axioms PlanarTiling.Shift.Axial.row_gap
-- PlanarTiling/RepeatedRows.lean
#print axioms PlanarTiling.Shift.Invariant.move
#print axioms PlanarTiling.Shift.Axial.sub
#print axioms PlanarTiling.Shift.Axial.window_eq
#print axioms PlanarTiling.Shift.repeat_patch
#print axioms PlanarTiling.Shift.Axial.repeated_rows
-- PlanarTiling/PhaseCircle.lean
#print axioms PlanarTiling.tailU_le
#print axioms PlanarTiling.compact_limit
#print axioms PlanarTiling.tail_limit
#print axioms PlanarTiling.Phase.continuous_frac
#print axioms PlanarTiling.Phase.onto
#print axioms PlanarTiling.Phase.frac_one
#print axioms PlanarTiling.Phase.frac_int
#print axioms PlanarTiling.Phase.rotation
-- PlanarTiling/PhaseHull.lean
#print axioms PlanarTiling.Phase.shift_cont
#print axioms PlanarTiling.Phase.plus_cont
#print axioms PlanarTiling.Phase.deriv_cont
#print axioms PlanarTiling.Phase.shift_deriv
#print axioms PlanarTiling.Phase.deriv_plus
#print axioms PlanarTiling.Phase.same_deriv
#print axioms PlanarTiling.Phase.hull_closed
#print axioms PlanarTiling.Phase.hull_shift
#print axioms PlanarTiling.Phase.hull_self
#print axioms PlanarTiling.Phase.hull_map
#print axioms PlanarTiling.Phase.hull_move
#print axioms PlanarTiling.Phase.hull_sub
#print axioms PlanarTiling.Phase.hull_plus
#print axioms PlanarTiling.Phase.hull_lift
#print axioms PlanarTiling.Phase.hull_equation
-- PlanarTiling/PhaseStabilizer.lean
#print axioms PlanarTiling.Phase.constants_closed
#print axioms PlanarTiling.Phase.constants_add
#print axioms PlanarTiling.Phase.constants_neg
#print axioms PlanarTiling.Phase.constants_sub
#print axioms PlanarTiling.Phase.constants_descend
#print axioms PlanarTiling.Phase.constants_linear
-- PlanarTiling/PhaseShear.lean
#print axioms PlanarTiling.Phase.derive_tilt
#print axioms PlanarTiling.Phase.tilt_lift
#print axioms PlanarTiling.Phase.slope
#print axioms PlanarTiling.Phase.tilt_limit
#print axioms PlanarTiling.Phase.shifted_tilt_limit
#print axioms PlanarTiling.Phase.constants_step
-- PlanarTiling/PhaseDensity.lean
#print axioms PlanarTiling.Phase.polynomial_hull
#print axioms PlanarTiling.Phase.polynomial_dense
#print axioms PlanarTiling.Phase.dense_upper
-- PlanarTiling/PhaseSample.lean
#print axioms PlanarTiling.Phase.sample_comp
#print axioms PlanarTiling.Phase.deriv_scale
#print axioms PlanarTiling.Phase.deriv_zero
#print axioms PlanarTiling.Phase.top_const
#print axioms PlanarTiling.Phase.sample_deriv
#print axioms PlanarTiling.Phase.deriv_sum
#print axioms PlanarTiling.Phase.sample_top
#print axioms PlanarTiling.Phase.sample_kill
-- PlanarTiling/PhasePeriod.lean
#print axioms PlanarTiling.Phase.cyclic_of_const
#print axioms PlanarTiling.Phase.Cyclic.derivative
#print axioms PlanarTiling.Phase.Cyclic.scaled
#print axioms PlanarTiling.Phase.Cyclic.sample
#print axioms PlanarTiling.Phase.Cyclic.torsion
#print axioms PlanarTiling.Phase.scaled_cyclic
#print axioms PlanarTiling.Phase.cyclic_of_sample
-- PlanarTiling/PhaseSplit.lean
#print axioms PlanarTiling.Phase.cyclic_or_dense
#print axioms PlanarTiling.Phase.dense_samples
#print axioms PlanarTiling.Phase.Cyclic.const_sample
#print axioms PlanarTiling.Phase.const_of_period
#print axioms PlanarTiling.Phase.Cyclic.sub
-- PlanarTiling/Mean.lean
#print axioms PlanarTiling.Average.Bdd.const
#print axioms PlanarTiling.Average.Bdd.comp
#print axioms PlanarTiling.Average.Bdd.add
#print axioms PlanarTiling.Average.Bdd.sub
#print axioms PlanarTiling.Average.Bdd.sum
#print axioms PlanarTiling.Average.avg_const
#print axioms PlanarTiling.Average.avg_mono
#print axioms PlanarTiling.Average.mean_bound
#print axioms PlanarTiling.Average.Bdd.limit
#print axioms PlanarTiling.Average.mean_const
#print axioms PlanarTiling.Average.mean_mono
#print axioms PlanarTiling.Average.mean_add
#print axioms PlanarTiling.Average.mean_sub
#print axioms PlanarTiling.Average.mean_sum
-- PlanarTiling/MeanShift.lean
#print axioms PlanarTiling.Average.avg_step
#print axioms PlanarTiling.Average.mean_step
#print axioms PlanarTiling.Average.mean_shift
#print axioms PlanarTiling.Average.zero_multiple
-- PlanarTiling/MeanZeros.lean
#print axioms PlanarTiling.Average.Sparse.nonneg
#print axioms PlanarTiling.Average.Sparse.add
#print axioms PlanarTiling.Average.sparse_zero
#print axioms PlanarTiling.Average.zeros_ne
#print axioms PlanarTiling.Average.zeros_realize
-- PlanarTiling/SequenceDiff.lean
#print axioms PlanarTiling.Average.Bdd.drop
#print axioms PlanarTiling.Average.Bdd.drop_iter
#print axioms PlanarTiling.Average.drop_mean
#print axioms PlanarTiling.Average.drop_const
#print axioms PlanarTiling.Average.drop_collapse
#print axioms PlanarTiling.Average.drop_periodic
#print axioms PlanarTiling.Average.phase_drop
#print axioms PlanarTiling.Average.drop_cont
#print axioms PlanarTiling.Average.drop_shift
-- PlanarTiling/QuietSequence.lean
#print axioms PlanarTiling.Average.phase_constant_of_hull
#print axioms PlanarTiling.Average.quiet_constant
-- PlanarTiling/DirectionMean.lean
#print axioms PlanarTiling.Average.Bdd.realOf
#print axioms PlanarTiling.Average.Bdd.trace
#print axioms PlanarTiling.Average.Bdd.project
#print axioms PlanarTiling.Average.Bdd.fall
#print axioms PlanarTiling.Average.project_sub
#print axioms PlanarTiling.Average.project_fall
#print axioms PlanarTiling.Average.project_period
#print axioms PlanarTiling.Average.project_keep
#print axioms PlanarTiling.Average.project_fixed
#print axioms PlanarTiling.Average.fall_trace
#print axioms PlanarTiling.Average.real_period
#print axioms PlanarTiling.Average.period_span
-- PlanarTiling/RealProduct.lean
#print axioms PlanarTiling.Average.product_empty
#print axioms PlanarTiling.Average.product_insert
#print axioms PlanarTiling.Average.product_integer
#print axioms PlanarTiling.Average.product_sub
#print axioms PlanarTiling.Average.Bdd.product
#print axioms PlanarTiling.Average.project_product
#print axioms PlanarTiling.Average.product_remainder
#print axioms PlanarTiling.Average.product_integer_zero
-- PlanarTiling/MeanDecomposition.lean
#print axioms PlanarTiling.Average.Shared.mono
#print axioms PlanarTiling.Average.project_variation
#print axioms PlanarTiling.Average.residual_period
#print axioms PlanarTiling.Average.decomposition
-- PlanarTiling/AlignedProduct.lean
#print axioms PlanarTiling.Average.piece_dilate
#print axioms PlanarTiling.Average.piece_dilate_inv
#print axioms PlanarTiling.Average.Shared.align
#print axioms PlanarTiling.Average.Aligned.mul
#print axioms PlanarTiling.Average.fall_keep
#print axioms PlanarTiling.Average.fall_iter_keep
#print axioms PlanarTiling.Average.Aligned.evaluate
#print axioms PlanarTiling.Average.Aligned.identity
-- PlanarTiling/Board.lean
#print axioms PlanarTiling.Average.Board.site_iff
#print axioms PlanarTiling.Average.Board.row_iff
#print axioms PlanarTiling.Average.Board.support_move
#print axioms PlanarTiling.Average.Board.support_delta
#print axioms PlanarTiling.Average.Board.support_piece
#print axioms PlanarTiling.Average.Board.restrict_sites
#print axioms PlanarTiling.Average.Board.conv_sites
#print axioms PlanarTiling.Average.Board.row_sites
#print axioms PlanarTiling.Average.Board.meets_of_eq
-- PlanarTiling/BoardRows.lean
#print axioms PlanarTiling.Average.Board.Meets.project
#print axioms PlanarTiling.Average.Board.row_from_int
#print axioms PlanarTiling.Average.Board.RowStable.period
#print axioms PlanarTiling.Average.Board.RowStable.nsmul
#print axioms PlanarTiling.Average.drop_sum
#print axioms PlanarTiling.Average.Board.RowStable.lower
-- PlanarTiling/Pattern.lean
#print axioms PlanarTiling.Average.Board.lamp_bounded
#print axioms PlanarTiling.Average.Board.conv_piece
#print axioms PlanarTiling.Average.Pattern.bdd
#print axioms PlanarTiling.Average.Pattern.h_bdd
#print axioms PlanarTiling.Average.Pattern.h_range
#print axioms PlanarTiling.Average.Pattern.h_period
#print axioms PlanarTiling.Average.Pattern.h_support
#print axioms PlanarTiling.Average.Pattern.meets
#print axioms PlanarTiling.Average.Pattern.step_ne
#print axioms PlanarTiling.Average.Pattern.aligned_allowed
-- PlanarTiling/ProjectedRows.lean
#print axioms PlanarTiling.Average.Pattern.higher
#print axioms PlanarTiling.Average.Pattern.polynomial
#print axioms PlanarTiling.Average.Pattern.row_period
#print axioms PlanarTiling.Average.Pattern.active_dense
-- PlanarTiling/PhasePartners.lean
#print axioms PlanarTiling.Phase.Cyclic.add
#print axioms PlanarTiling.Phase.cyclic_sum
#print axioms PlanarTiling.Phase.partner
#print axioms PlanarTiling.Average.Pattern.same_site
#print axioms PlanarTiling.Average.Pattern.same_row
#print axioms PlanarTiling.Average.Pattern.active_mem
-- PlanarTiling/SaturatedRow.lean
#print axioms PlanarTiling.Average.Pattern.row_ge_one
#print axioms PlanarTiling.Average.Pattern.off_row
#print axioms PlanarTiling.Average.Pattern.separate_rows
#print axioms PlanarTiling.Average.Pattern.partner_zero
-- PlanarTiling/QuietLattice.lean
#print axioms PlanarTiling.Average.quiet_product
#print axioms PlanarTiling.Average.quiet_filter
#print axioms PlanarTiling.Average.zero_span
#print axioms PlanarTiling.Average.integer_part
-- PlanarTiling/PhaseElimination.lean
#print axioms PlanarTiling.Average.Pattern.quiet_partner
#print axioms PlanarTiling.Average.Pattern.phase_cyclic
-- PlanarTiling/CommonStep.lean
#print axioms PlanarTiling.Average.simultaneously
#print axioms PlanarTiling.Average.Shared.nsmul
#print axioms PlanarTiling.Average.area_nsmul_ne
#print axioms PlanarTiling.Average.Pattern.uniform_phase
#print axioms PlanarTiling.Average.Pattern.common_step
-- PlanarTiling/Filling.lean
#print axioms PlanarTiling.Average.Bit.unit
#print axioms PlanarTiling.Average.frac_endpoints
#print axioms PlanarTiling.Average.Pattern.filling
#print axioms PlanarTiling.Average.Filling.values
-- PlanarTiling/ExtremeMean.lean
#print axioms PlanarTiling.Average.Shared.zsmul
#print axioms PlanarTiling.Average.bdd_unit
#print axioms PlanarTiling.Average.Filling.project_identity
#print axioms PlanarTiling.Average.Filling.projection_bound
#print axioms PlanarTiling.Average.Filling.extreme
#print axioms PlanarTiling.Average.Filling.match_limit
-- PlanarTiling/FillingLimit.lean
#print axioms PlanarTiling.Average.agree_exists
#print axioms PlanarTiling.Average.Agrees.sum
#print axioms PlanarTiling.Average.Agrees.support_subset
#print axioms PlanarTiling.Average.Agrees.pass
#print axioms PlanarTiling.Average.Agrees.periodic
#print axioms PlanarTiling.Average.Agrees.meets
#print axioms PlanarTiling.Average.Agrees.rows
#print axioms PlanarTiling.Average.Filling.limit
-- PlanarTiling/FillingDirections.lean
#print axioms PlanarTiling.Average.Follows.limit
#print axioms PlanarTiling.Average.Filling.next
#print axioms PlanarTiling.Average.Filling.process
#print axioms PlanarTiling.Average.Follows.line
-- PlanarTiling/Sampling.lean
#print axioms PlanarTiling.Average.Filling.unique
#print axioms PlanarTiling.Average.Filling.bit_sample
-- PlanarTiling/RowSampling.lean
#print axioms PlanarTiling.Average.pick_across
#print axioms PlanarTiling.Average.pick_along
#print axioms PlanarTiling.Average.Board.RowStable.pick_eq
#print axioms PlanarTiling.Average.pick_supported
#print axioms PlanarTiling.Average.Filling.filled_binary
#print axioms PlanarTiling.Average.Filling.filled_sites
#print axioms PlanarTiling.Average.Filling.filled_sum
#print axioms PlanarTiling.Average.Filling.filled_period
-- PlanarTiling/StepMultiples.lean
#print axioms PlanarTiling.Shift.Residues.line_multiple
#print axioms PlanarTiling.Shift.Residues.piece
#print axioms PlanarTiling.Shift.Shortest.allowed_multiple
#print axioms PlanarTiling.Average.Board.index
#print axioms PlanarTiling.Average.Board.pairs
-- PlanarTiling/TransverseStep.lean
#print axioms PlanarTiling.Average.area_flip
#print axioms PlanarTiling.Average.area_independent
#print axioms PlanarTiling.Average.choose_transverse
#print axioms PlanarTiling.Average.Board.transverse
#print axioms PlanarTiling.Average.Filling.period_multiple
-- PlanarTiling/BoardPeriod.lean
#print axioms PlanarTiling.Average.real_bit_lamp
#print axioms PlanarTiling.Average.lamp_period_of_real
#print axioms PlanarTiling.Average.det_nsmul
#print axioms PlanarTiling.Average.Filling.to_binary
#print axioms PlanarTiling.Average.Board.periodize
-- PlanarTiling/ExactBoard.lean
#print axioms PlanarTiling.Average.restrict_tile
#print axioms PlanarTiling.Average.good_set
#print axioms PlanarTiling.Average.extend_site_period
#print axioms PlanarTiling.Average.exact_board
-- PlanarTiling/LatticeTarget.lean
#print axioms PlanarTiling.Shift.saturated_period
#print axioms PlanarTiling.Shift.two_factors
#print axioms PlanarTiling.Shift.lattice_target
#print axioms PlanarTiling.Shift.periodic_target
-- PlanarTiling/GraphPeriods.lean
#print axioms PlanarTiling.periodize_flc
#print axioms PlanarTiling.full_flc
#print axioms PlanarTiling.periodic_iff_flc
#print axioms PlanarTiling.graph_periods
#print axioms PlanarTiling.star_no_flc_via_periodization
-- PlanarTiling/StripPeriods.lean
#print axioms PlanarTiling.Shift.strip_mem
#print axioms PlanarTiling.Shift.strip_vertical
#print axioms PlanarTiling.Shift.strip_residues
#print axioms PlanarTiling.Shift.strip_target
#print axioms PlanarTiling.Shift.positive_side
#print axioms PlanarTiling.Shift.strip_periods
-- PlanarTiling/PeriodicRegion.lean
#print axioms PlanarTiling.lemma121
-- PlanarTiling/VerticalWindow.lean
#print axioms PlanarTiling.Strip.offset_unique
#print axioms PlanarTiling.Strip.window_meas
#print axioms PlanarTiling.Strip.windows
-- PlanarTiling/StripLabels.lean
#print axioms PlanarTiling.Strip.conv_void
#print axioms PlanarTiling.Strip.account_labels
#print axioms PlanarTiling.Strip.Layer.independent
#print axioms PlanarTiling.Strip.Layer.unique
#print axioms PlanarTiling.Strip.Layer.points
#print axioms PlanarTiling.Strip.Layer.labels
-- PlanarTiling/StripSections.lean
#print axioms PlanarTiling.Strip.ae_sections
#print axioms PlanarTiling.Strip.account_length
#print axioms PlanarTiling.Strip.height_nonzero
-- PlanarTiling/FoldHeight.lean
#print axioms PlanarTiling.Strip.Layer.cut_spec
#print axioms PlanarTiling.Strip.Layer.sum_cut
#print axioms PlanarTiling.Strip.Layer.balance
-- PlanarTiling/StripCross.lean
#print axioms PlanarTiling.Strip.Layer.cross_swap
#print axioms PlanarTiling.Strip.Layer.cross_grid
#print axioms PlanarTiling.Strip.Layer.cross_pos
#print axioms PlanarTiling.Strip.Layer.common_value
#print axioms PlanarTiling.Strip.Layer.cross_values
-- PlanarTiling/StripFamily.lean
#print axioms PlanarTiling.Strip.entry_indexed
#print axioms PlanarTiling.Strip.strip_pieces
-- PlanarTiling/StripAssembly.lean
#print axioms PlanarTiling.Strip.Source.periodize
#print axioms PlanarTiling.Strip.side_multiple
#print axioms PlanarTiling.Strip.common_layers
#print axioms PlanarTiling.Strip.combine
-- PlanarTiling/PlaneEquiv.lean
#print axioms PlanarTiling.volume_plane_haar
#print axioms PlanarTiling.Change.nulls
#print axioms PlanarTiling.Change.image
#print axioms PlanarTiling.Change.admissible
#print axioms PlanarTiling.Change.covers
#print axioms PlanarTiling.Change.tile
-- PlanarTiling/ChangePresentation.lean
#print axioms PlanarTiling.vertical_change
#print axioms PlanarTiling.Change.presentation
-- PlanarTiling/StableStrip.lean
#print axioms PlanarTiling.NormalForm.pull
#print axioms PlanarTiling.StableStrips.normal
#print axioms PlanarTiling.A_of_stable
-- PlanarTiling/BorelTile.lean
#print axioms PlanarTiling.Covers.congr_tile
#print axioms PlanarTiling.borel_subtile
#print axioms PlanarTiling.A_of_borel_stable
-- PlanarTiling/ShiftDeterminant.lean
#print axioms PlanarTiling.Shift.crossterms
#print axioms PlanarTiling.Shift.prod_mono
#print axioms PlanarTiling.Shift.shift_det
#print axioms PlanarTiling.Shift.shift_system
-- PlanarTiling/ShiftSystem.lean
#print axioms PlanarTiling.Shift.all_differences
#print axioms PlanarTiling.Shift.permStep_ne
-- PlanarTiling/FiniteTests.lean
#print axioms PlanarTiling.Shift.finite_tests
-- PlanarTiling/SmallSteps.lean
#print axioms PlanarTiling.Shift.pull_differences
#print axioms PlanarTiling.Shift.map_permStep
#print axioms PlanarTiling.Shift.evalSmall_limit
-- PlanarTiling/SmallSystem.lean
#print axioms PlanarTiling.Shift.small_local
#print axioms PlanarTiling.Shift.small_system
-- PlanarTiling/DistinctRows.lean
#print axioms PlanarTiling.Shift.separate_rowsums
#print axioms PlanarTiling.Shift.permSum_rows
#print axioms PlanarTiling.Shift.late_matrix
-- PlanarTiling/SmallProduct.lean
#print axioms PlanarTiling.Shift.permSum_limit
#print axioms PlanarTiling.Shift.permStep_limit
#print axioms PlanarTiling.Shift.small_product
-- PlanarTiling/BallDifference.lean
#print axioms PlanarTiling.Shift.ZeroBall.mono
#print axioms PlanarTiling.Shift.walk_dist
#print axioms PlanarTiling.Shift.ZeroBall.walk
#print axioms PlanarTiling.Shift.ZeroBall.multiple
-- PlanarTiling/BallProduct.lean
#print axioms PlanarTiling.Shift.apply_insert
#print axioms PlanarTiling.Shift.apply_insert'
#print axioms PlanarTiling.Shift.ZeroBall.telescope
-- PlanarTiling/IntegerLaw.lean
#print axioms PlanarTiling.integer_law
-- PlanarTiling/ClosedProduct.lean
#print axioms PlanarTiling.Shift.cube_congr
#print axioms PlanarTiling.Shift.closed_product
-- PlanarTiling/LimitRay.lean
#print axioms PlanarTiling.Shift.unitStep_norm
#print axioms PlanarTiling.Shift.unitLimit
#print axioms PlanarTiling.Shift.round_limit
-- PlanarTiling/LocalSeparation.lean
#print axioms PlanarTiling.Shift.rays_zero
#print axioms PlanarTiling.Shift.separate_local
-- PlanarTiling/LocalRadical.lean
#print axioms PlanarTiling.Shift.cube_bound
#print axioms PlanarTiling.Shift.ZeroBall.affine
#print axioms PlanarTiling.Shift.ZeroBall.once
-- PlanarTiling/DeleteParallel.lean
#print axioms PlanarTiling.Shift.MixedZero.shrink
#print axioms PlanarTiling.Shift.delete_parallel
-- PlanarTiling/SimpleRays.lean
#print axioms PlanarTiling.Shift.simplify_rays
#print axioms PlanarTiling.Shift.simple_local
-- PlanarTiling/ConstantBall.lean
#print axioms PlanarTiling.Shift.ConstantOn.mono
#print axioms PlanarTiling.Shift.constant_of_invariance
#print axioms PlanarTiling.Shift.constant_ball
-- PlanarTiling/LineSeparation.lean
#print axioms PlanarTiling.Shift.SimpleRays.only_one
#print axioms PlanarTiling.Shift.separate_line
-- PlanarTiling/WindowGlue.lean
#print axioms PlanarTiling.Shift.NearAE.eventually
#print axioms PlanarTiling.Shift.NearAE.and
#print axioms PlanarTiling.Shift.NearAE.mono
#print axioms PlanarTiling.Shift.glue_ae
#print axioms PlanarTiling.Shift.NearAE.exists
#print axioms PlanarTiling.Shift.constant_glue
-- PlanarTiling/IntervalGroups.lean
#print axioms PlanarTiling.Shift.separate_interval
#print axioms PlanarTiling.Shift.groupTotal_bound
#print axioms PlanarTiling.Shift.groupTotal_sum
-- PlanarTiling/ActiveColors.lean
#print axioms PlanarTiling.Shift.Active.same
#print axioms PlanarTiling.Shift.active_together
-- PlanarTiling/ExactAlignment.lean
#print axioms PlanarTiling.Shift.exact_alignment
-- PlanarTiling/MeasurableLoss.lean
#print axioms PlanarTiling.measurable_loss
-- PlanarTiling/LabelLoss.lean
#print axioms PlanarTiling.label_loss
#print axioms PlanarTiling.simultaneous_loss
-- PlanarTiling/FirstVertices.lean
#print axioms PlanarTiling.Shift.first_vertices
-- PlanarTiling/TransverseCoordinates.lean
#print axioms PlanarTiling.Ray.continuous_det
#print axioms PlanarTiling.Ray.continuous_det'
#print axioms PlanarTiling.Ray.det_add
#print axioms PlanarTiling.Ray.det_sub
#print axioms PlanarTiling.Ray.det_smul
#print axioms PlanarTiling.Ray.det_self
#print axioms PlanarTiling.Ray.dual_spec
#print axioms PlanarTiling.Ray.split
#print axioms PlanarTiling.Ray.sample_eq
#print axioms PlanarTiling.Ray.sample_transverse
#print axioms PlanarTiling.Ray.sample_cont
#print axioms PlanarTiling.Ray.sample_nulls
-- PlanarTiling/ParameterBox.lean
#print axioms PlanarTiling.Ray.box_mem
#print axioms PlanarTiling.Ray.box_meas
#print axioms PlanarTiling.Ray.volume_box
#print axioms PlanarTiling.Ray.floorMass_pos
#print axioms PlanarTiling.Ray.lower_box
#print axioms PlanarTiling.Ray.component_cont
#print axioms PlanarTiling.Ray.component_self
#print axioms PlanarTiling.Ray.offset_cont
#print axioms PlanarTiling.Ray.offset_add
#print axioms PlanarTiling.Ray.offset_sub
-- PlanarTiling/MixedOffsets.lean
#print axioms PlanarTiling.Ray.transverse
#print axioms PlanarTiling.Ray.two_parameters
#print axioms PlanarTiling.Ray.mixedFaces_iff
#print axioms PlanarTiling.Ray.correct_offset
-- PlanarTiling/MixedLoss.lean
#print axioms PlanarTiling.Ray.mixed_loss
#print axioms PlanarTiling.Ray.vertex_match
-- PlanarTiling/FrequentValue.lean
#print axioms PlanarTiling.Ray.frequentValue_bound
#print axioms PlanarTiling.Ray.frequentValue_meas
#print axioms PlanarTiling.Ray.frequentValue_mass
-- PlanarTiling/TypicalBase.lean
#print axioms PlanarTiling.Ray.test_meas
#print axioms PlanarTiling.Ray.cost_cont
#print axioms PlanarTiling.Ray.typical
-- PlanarTiling/ParameterRange.lean
#print axioms PlanarTiling.Ray.low_cost
#print axioms PlanarTiling.Ray.good_bases
-- PlanarTiling/CommonParameters.lean
#print axioms PlanarTiling.Ray.Good.common
#print axioms PlanarTiling.Ray.compareAt_bound
#print axioms PlanarTiling.Ray.label_meas
-- PlanarTiling/RidgeSum.lean
#print axioms PlanarTiling.Ray.Good.difference
#print axioms PlanarTiling.Ray.ridge_sum
-- PlanarTiling/LocalFilters.lean
#print axioms PlanarTiling.Shift.nearAE_iff
#print axioms PlanarTiling.Shift.constantNear_iff
#print axioms PlanarTiling.Shift.two_letters
-- PlanarTiling/LabelLimit.lean
#print axioms PlanarTiling.label_limit
-- PlanarTiling/PureColor.lean
#print axioms PlanarTiling.Ray.Pure.binary
#print axioms PlanarTiling.Ray.Pure.at_one
#print axioms PlanarTiling.Ray.ColorAt.eq
#print axioms PlanarTiling.Ray.pure_intersection
#print axioms PlanarTiling.Ray.pure_pair
-- PlanarTiling/SliceLabels.lean
#print axioms PlanarTiling.Ray.letter_limit
#print axioms PlanarTiling.Ray.singular_line
-- PlanarTiling/Accumulation.lean
#print axioms PlanarTiling.Ray.accumulated_lines
-- PlanarTiling/RayChart.lean
#print axioms PlanarTiling.Ray.chart_exists
#print axioms PlanarTiling.Ray.rate_expression
#print axioms PlanarTiling.Ray.distinct_rate
-- PlanarTiling/ChartSlices.lean
#print axioms PlanarTiling.Ray.Chart.nz
#print axioms PlanarTiling.Ray.Chart.transverse_other
#print axioms PlanarTiling.Ray.Chart.slopes_injective
#print axioms PlanarTiling.Ray.Chart.slice_formula
#print axioms PlanarTiling.Ray.Chart.typical_slices
-- PlanarTiling/NullCoordinates.lean
#print axioms PlanarTiling.Ray.scale_near
#print axioms PlanarTiling.Ray.transverse_nulls
#print axioms PlanarTiling.Ray.transverse_near
-- PlanarTiling/DominantRay.lean
#print axioms PlanarTiling.Ray.Chart.others_constant
#print axioms PlanarTiling.Ray.Chart.dominant
-- PlanarTiling/IsolatedJump.lean
#print axioms PlanarTiling.Ray.neg_preserves
#print axioms PlanarTiling.Ray.reflection_sum
#print axioms PlanarTiling.Ray.mirror_lim
#print axioms PlanarTiling.Ray.mirror_det
-- PlanarTiling/TwoColors.lean
#print axioms PlanarTiling.Ray.two_of_mirror
#print axioms PlanarTiling.Ray.Chart.isolated
#print axioms PlanarTiling.Ray.Chart.split
-- PlanarTiling/LocalDirection.lean
#print axioms PlanarTiling.Ray.AlongRay.straight
#print axioms PlanarTiling.Ray.local_periods
-- PlanarTiling/TwoMove.lean
#print axioms PlanarTiling.Ray.PairColor.off
#print axioms PlanarTiling.Ray.PairColor.total
#print axioms PlanarTiling.Ray.pair_shift
#print axioms PlanarTiling.Ray.TwoColors.direction
-- PlanarTiling/LocalPartition.lean
#print axioms PlanarTiling.Ray.local_partition
-- PlanarTiling/StraightWindows.lean
#print axioms PlanarTiling.Ray.Flat.eventually
#print axioms PlanarTiling.Ray.Flat.straight
#print axioms PlanarTiling.Ray.move_tendsto
#print axioms PlanarTiling.Ray.Straight.eventually
#print axioms PlanarTiling.Ray.Straight.parallel
#print axioms PlanarTiling.Ray.Straight.propagate
-- PlanarTiling/CrossFlat.lean
#print axioms PlanarTiling.Ray.short_split
#print axioms PlanarTiling.Ray.cross_flat
-- PlanarTiling/LongLines.lean
#print axioms PlanarTiling.Ray.edge_closed
#print axioms PlanarTiling.Ray.slide_line
#print axioms PlanarTiling.Ray.whole_line
-- PlanarTiling/GlobalRays.lean
#print axioms PlanarTiling.Ray.intersect_lines
#print axioms PlanarTiling.Ray.Directed.global
#print axioms PlanarTiling.Ray.slide_near
#print axioms PlanarTiling.Ray.slide_all
-- PlanarTiling/Mobile.lean
#print axioms PlanarTiling.Ray.Mobile.inject
#print axioms PlanarTiling.Ray.Mobile.directed
-- PlanarTiling/Profile.lean
#print axioms PlanarTiling.Ray.invariant_profile
#print axioms PlanarTiling.Ray.profiles
-- PlanarTiling/ActiveProfile.lean
#print axioms PlanarTiling.Ray.Mobile.active_profile
#print axioms PlanarTiling.Ray.restrict_active
#print axioms PlanarTiling.Ray.image_window
-- PlanarTiling/ProjectMotion.lean
#print axioms PlanarTiling.Ray.project_motion
-- PlanarTiling/MobileLine.lean
#print axioms PlanarTiling.Ray.Mobile.align
#print axioms PlanarTiling.Ray.mobile_line
#print axioms PlanarTiling.Ray.finite_align
-- PlanarTiling/SiteLimit.lean
#print axioms PlanarTiling.Sites.Gap.locFinite
#print axioms PlanarTiling.Sites.limits_distinct
#print axioms PlanarTiling.Sites.limit_gap
#print axioms PlanarTiling.Sites.limit_finite
-- PlanarTiling/Tracks.lean
#print axioms PlanarTiling.Sites.meet
#print axioms PlanarTiling.Sites.limit_tracks
#print axioms PlanarTiling.Sites.Tracks.unique
-- PlanarTiling/TrackWindow.lean
#print axioms PlanarTiling.Sites.Tracks.finite
#print axioms PlanarTiling.Sites.Tracks.inject
#print axioms PlanarTiling.Sites.Tracks.window
-- PlanarTiling/TrackCovers.lean
#print axioms PlanarTiling.Sites.Tracks.covers
#print axioms PlanarTiling.Sites.compact_tilings
-- PlanarTiling/TrackClasses.lean
#print axioms PlanarTiling.Sites.clean_ultra
#print axioms PlanarTiling.Sites.color_eq
#print axioms PlanarTiling.Sites.step_color
#print axioms PlanarTiling.Sites.step_small
#print axioms PlanarTiling.Sites.Clean.distinct
-- PlanarTiling/ColorCoverage.lean
#print axioms PlanarTiling.Sites.paint_meas
#print axioms PlanarTiling.Sites.paint_pure
#print axioms PlanarTiling.Sites.paint_active
#print axioms PlanarTiling.Sites.paint_congr
-- PlanarTiling/ColorWindow.lean
#print axioms PlanarTiling.Sites.Tracks.color_window
-- PlanarTiling/Displacement.lean
#print axioms PlanarTiling.Sites.ParallelPaint.congr
#print axioms PlanarTiling.Sites.Tracks.mobile
#print axioms PlanarTiling.Sites.limiting_displacements
#print axioms PlanarTiling.Sites.lemma71
-- PlanarTiling/Attainable.lean
#print axioms PlanarTiling.Covers.recenter
#print axioms PlanarTiling.Sites.difference_mem
#print axioms PlanarTiling.Sites.ParallelPaint.same
-- PlanarTiling/AnchoredMotion.lean
#print axioms PlanarTiling.Sites.anchored_motion
-- PlanarTiling/LineTests.lean
#print axioms PlanarTiling.Sites.finite_tests
#print axioms PlanarTiling.Sites.attainable_closed
#print axioms PlanarTiling.Sites.short_compact
#print axioms PlanarTiling.Sites.finite_lines
-- PlanarTiling/Radial.lean
#print axioms PlanarTiling.Sites.transverse_zero
#print axioms PlanarTiling.Sites.finite_radial
#print axioms PlanarTiling.Sites.radial_local
-- PlanarTiling/SlidingColors.lean
#print axioms PlanarTiling.Sites.paint_iff
#print axioms PlanarTiling.Sites.ParallelPaint.lights
#print axioms PlanarTiling.Sites.ParallelPaint.recolor
#print axioms PlanarTiling.Sites.ParallelPaint.slide
-- PlanarTiling/CrossEdge.lean
#print axioms PlanarTiling.Sites.crossing_edge
#print axioms PlanarTiling.Sites.ParallelPaint.slide_difference
#print axioms PlanarTiling.Sites.split_of_mixed
-- PlanarTiling/SplitDirections.lean
#print axioms PlanarTiling.Sites.segment_direction
#print axioms PlanarTiling.Sites.finite_split
-- PlanarTiling/ForceSplit.lean
#print axioms PlanarTiling.Sites.Tracks.split_or_rigid
#print axioms PlanarTiling.Sites.split_of_nonflc
-- PlanarTiling/VerticalLines.lean
#print axioms PlanarTiling.Project.axis_ne
#print axioms PlanarTiling.Project.axis_zero
#print axioms PlanarTiling.Project.segment_line
#print axioms PlanarTiling.Project.sliding_local
-- PlanarTiling/SplitColumns.lean
#print axioms PlanarTiling.Project.other_columns
#print axioms PlanarTiling.Project.same_column
#print axioms PlanarTiling.Project.columns_local
#print axioms PlanarTiling.Project.split_columns
-- PlanarTiling/RotateSplit.lean
#print axioms PlanarTiling.Project.pull_push
#print axioms PlanarTiling.Project.light_change
#print axioms PlanarTiling.Project.paint_change
#print axioms PlanarTiling.Project.rotate_paint
#print axioms PlanarTiling.Project.rotate_split
#print axioms PlanarTiling.Project.orient_nonflc
-- PlanarTiling/Footprint.lean
#print axioms PlanarTiling.Project.height_meas
#print axioms PlanarTiling.Project.foot_meas
#print axioms PlanarTiling.Project.foot_pos
#print axioms PlanarTiling.Project.foot_iff
#print axioms PlanarTiling.Project.foot_subset
#print axioms PlanarTiling.Project.foot_bounded
#print axioms PlanarTiling.Project.line_hit
#print axioms PlanarTiling.Project.hits_foot
-- PlanarTiling/ColumnTags.lean
#print axioms PlanarTiling.Project.Touch.symm
#print axioms PlanarTiling.Project.touch_refl
#print axioms PlanarTiling.Project.vertical_profile
#print axioms PlanarTiling.Project.touch_color
-- PlanarTiling/Coherent.lean
#print axioms PlanarTiling.Project.regular_ae
#print axioms PlanarTiling.Project.hits_plane
#print axioms PlanarTiling.Project.typical_ae
#print axioms PlanarTiling.Project.Typical.paints
#print axioms PlanarTiling.Project.coherent_iff
-- PlanarTiling/ProjectionGraph.lean
#print axioms PlanarTiling.Project.member_self
#print axioms PlanarTiling.Project.component_mono
#print axioms PlanarTiling.Project.component_block
#print axioms PlanarTiling.Project.component_back
#print axioms PlanarTiling.Project.Block.contains
#print axioms PlanarTiling.Project.component_eq
#print axioms PlanarTiling.Project.Edge.in_component
#print axioms PlanarTiling.Project.Block.complement
#print axioms PlanarTiling.Project.Block.inter
-- PlanarTiling/ColorBlocks.lean
#print axioms PlanarTiling.Project.Coherent.block
#print axioms PlanarTiling.Project.col_mem
#print axioms PlanarTiling.Project.Coherent.on_component
#print axioms PlanarTiling.Project.mark_iff
#print axioms PlanarTiling.Project.Block.tags
#print axioms PlanarTiling.Project.Block.slide
#print axioms PlanarTiling.Project.Block.across
-- PlanarTiling/BlockTargets.lean
#print axioms PlanarTiling.Project.part_subset
#print axioms PlanarTiling.Project.part_cols
#print axioms PlanarTiling.Project.Typical.band_iff
#print axioms PlanarTiling.Project.Block.solves
#print axioms PlanarTiling.Project.Block.accounts
-- PlanarTiling/LongComponents.lean
#print axioms PlanarTiling.Project.large_block
#print axioms PlanarTiling.Project.large_member
#print axioms PlanarTiling.Project.large_disjoint
#print axioms PlanarTiling.Project.edge_bound
#print axioms PlanarTiling.Project.dense_long
#print axioms PlanarTiling.Project.finitely_many_long
-- PlanarTiling/TwoComponents.lean
#print axioms PlanarTiling.Project.TwoLong.other
#print axioms PlanarTiling.Project.component_cross
#print axioms PlanarTiling.Project.lemma81
#print axioms PlanarTiling.Project.cor83
-- PlanarTiling/DenseComponents.lean
#print axioms PlanarTiling.Project.column_near
#print axioms PlanarTiling.Project.dense_parts
-- PlanarTiling/FirstLive.lean
#print axioms PlanarTiling.LinearWindow.first_live
#print axioms PlanarTiling.LinearWindow.oriented
#print axioms PlanarTiling.LinearWindow.scaled_local
-- PlanarTiling/WindowSum.lean
#print axioms PlanarTiling.LinearWindow.finite_sum
#print axioms PlanarTiling.LinearWindow.sum_sub
#print axioms PlanarTiling.LinearWindow.sum_shift
#print axioms PlanarTiling.LinearWindow.Constant.shift
#print axioms PlanarTiling.LinearWindow.Constant.sub
#print axioms PlanarTiling.LinearWindow.subtract_local
#print axioms PlanarTiling.LinearWindow.shifted_support
#print axioms PlanarTiling.LinearWindow.shift_local
-- PlanarTiling/WindowUnique.lean
#print axioms PlanarTiling.LinearWindow.Kernel.bdd
#print axioms PlanarTiling.LinearWindow.Kernel.bound
#print axioms PlanarTiling.LinearWindow.first_atom
#print axioms PlanarTiling.LinearWindow.interval_zero
-- PlanarTiling/RepeatWindow.lean
#print axioms PlanarTiling.LinearWindow.patch_period
#print axioms PlanarTiling.LinearWindow.no_hole
#print axioms PlanarTiling.LinearWindow.uniform_centres
-- PlanarTiling/LinePeriods.lean
#print axioms PlanarTiling.LinearWindow.period_list
#print axioms PlanarTiling.LinearWindow.finite_alphabet_period
-- PlanarTiling/ColumnSteps.lean
#print axioms PlanarTiling.Project.vertical_local
#print axioms PlanarTiling.Project.level_diffs
#print axioms PlanarTiling.Project.level_flc
#print axioms PlanarTiling.Project.light_on
#print axioms PlanarTiling.Project.light_off
#print axioms PlanarTiling.Project.light_support
#print axioms PlanarTiling.Project.Sections.constant
#print axioms PlanarTiling.Project.column_steps
-- PlanarTiling/ExtremeColumn.lean
#print axioms PlanarTiling.Project.long_all
#print axioms PlanarTiling.Project.Block.proper_local
#print axioms PlanarTiling.Project.oriented_below
#print axioms PlanarTiling.Project.extreme_exists
#print axioms PlanarTiling.Project.Block.extreme
-- PlanarTiling/BoundarySlice.lean
#print axioms PlanarTiling.Project.Extreme.first
#print axioms PlanarTiling.Project.line_typical
#print axioms PlanarTiling.Project.alone_section
#print axioms PlanarTiling.Project.Block.edge_section
#print axioms PlanarTiling.Project.edge_steps
-- PlanarTiling/ColumnResidues.lean
#print axioms PlanarTiling.Project.neg_lift
#print axioms PlanarTiling.Project.neg_injective
#print axioms PlanarTiling.Project.Repeats.int
#print axioms PlanarTiling.Project.baseZ_finite
#print axioms PlanarTiling.Project.baseZ_injective
#print axioms PlanarTiling.Project.Repeats.baseZ_range
-- PlanarTiling/PackedLength.lean
#print axioms PlanarTiling.Project.occupied_union
#print axioms PlanarTiling.Project.occupied_meas
#print axioms PlanarTiling.Project.Pack.size
#print axioms PlanarTiling.Project.Sections.pack
#print axioms PlanarTiling.Project.Sections.size
-- PlanarTiling/ReflectSection.lean
#print axioms PlanarTiling.Project.Pack.reflect
#print axioms PlanarTiling.Project.Sections.reverse
-- PlanarTiling/ReflectionConflict.lean
#print axioms PlanarTiling.Project.level_meas
#print axioms PlanarTiling.Project.reflection_conflict
#print axioms PlanarTiling.Project.Block.fills
-- PlanarTiling/IsolatedColumns.lean
#print axioms PlanarTiling.Project.Isolated.mem
#print axioms PlanarTiling.Project.Fills.isolated
#print axioms PlanarTiling.Project.isolated_component
#print axioms PlanarTiling.Project.isolated_fills
#print axioms PlanarTiling.Project.singleton_edge
#print axioms PlanarTiling.Project.one_sided_component
#print axioms PlanarTiling.Project.column_cases
-- PlanarTiling/ColumnLength.lean
#print axioms PlanarTiling.Project.level_bounded
#print axioms PlanarTiling.Project.length_pos
#print axioms PlanarTiling.Project.length_off
#print axioms PlanarTiling.Project.Fills.multiple
#print axioms PlanarTiling.Project.levels_nonempty
#print axioms PlanarTiling.Project.height_uniform
#print axioms PlanarTiling.Project.period_ratio
-- PlanarTiling/CommonColumn.lean
#print axioms PlanarTiling.Project.uniform_of_some
#print axioms PlanarTiling.Project.column_period
#print axioms PlanarTiling.Project.split_or_two
-- PlanarTiling/CountComponents.lean
#print axioms PlanarTiling.Project.window_count
#print axioms PlanarTiling.Project.long_count
#print axioms PlanarTiling.Project.lemma82
-- PlanarTiling/ProjectionShift.lean
#print axioms PlanarTiling.Project.lone_subset
#print axioms PlanarTiling.Project.Touch.shift
#print axioms PlanarTiling.Project.Repeats.neg
#print axioms PlanarTiling.Project.Repeats.nat
#print axioms PlanarTiling.Project.shift_path
#print axioms PlanarTiling.Project.shift_component
#print axioms PlanarTiling.Project.shift_lone
#print axioms PlanarTiling.Project.lone_period
#print axioms PlanarTiling.Project.shifted_long
-- PlanarTiling/ComponentPeriod.lean
#print axioms PlanarTiling.Project.repeat_component
#print axioms PlanarTiling.Project.common_components
#print axioms PlanarTiling.Project.band_period
-- PlanarTiling/ComponentPartition.lean
#print axioms PlanarTiling.Project.lone_block
#print axioms PlanarTiling.Project.piece_block
#print axioms PlanarTiling.Project.lone_not_large
#print axioms PlanarTiling.Project.piece_unique
#print axioms PlanarTiling.Project.piece_contains
#print axioms PlanarTiling.Project.bands_partition
-- PlanarTiling/CopyColumn.lean
#print axioms PlanarTiling.Project.at_lone
#print axioms PlanarTiling.Project.copy_lone
#print axioms PlanarTiling.Project.copied_law
-- PlanarTiling/LoneLayer.lean
#print axioms PlanarTiling.Project.finite_product
#print axioms PlanarTiling.Project.solve_hits
#print axioms PlanarTiling.Project.lone_layer
-- PlanarTiling/ColumnMotion.lean
#print axioms PlanarTiling.Project.eventually_fixed
#print axioms PlanarTiling.Project.on_fixed_column
#print axioms PlanarTiling.Project.common_motion
-- PlanarTiling/StableProjection.lean
#print axioms PlanarTiling.Project.cols_recenter
#print axioms PlanarTiling.Project.recenter_cols_eq
#print axioms PlanarTiling.Project.fixed_pair
-- PlanarTiling/StableComplexity.lean
#print axioms PlanarTiling.Project.anchor_pair
#print axioms PlanarTiling.Project.StableProjection.component_flc
-- PlanarTiling/GridAssembly.lean
#print axioms PlanarTiling.Project.residues_of_cols
#print axioms PlanarTiling.Project.GoodProjection.normal
-- PlanarTiling/ProjectionTasks.lean
#print axioms PlanarTiling.Project.NoTwo.change
#print axioms PlanarTiling.Project.measurable_change
#print axioms PlanarTiling.Project.normal_of_projection_tasks
#print axioms PlanarTiling.Project.A_of_projection_tasks
-- PlanarTiling/MinimalColumns.lean
#print axioms PlanarTiling.Project.cols_limit_subset
#print axioms PlanarTiling.Project.ClosedFamily.lower_bound
#print axioms PlanarTiling.Project.ClosedFamily.minimal
#print axioms PlanarTiling.Project.MinCols.limit_eq
#print axioms PlanarTiling.Project.MinCols.stable
-- PlanarTiling/RecurrentColumns.lean
#print axioms PlanarTiling.Project.vertical_preserves
#print axioms PlanarTiling.Project.MinCols.thick
-- PlanarTiling/ProjectedFamily.lean
#print axioms PlanarTiling.Project.MinCols.recurrent
#print axioms PlanarTiling.Project.limit_cover
#print axioms PlanarTiling.Project.restricted_closed
#print axioms PlanarTiling.Project.recurrent_subprojection
#print axioms PlanarTiling.Project.single_of_period
-- PlanarTiling/MarkedCovers.lean
#print axioms PlanarTiling.Project.mark_limit
#print axioms PlanarTiling.Project.track_difference
#print axioms PlanarTiling.Project.limit_differences
#print axioms PlanarTiling.Project.Touch.of_sub_eq
#print axioms PlanarTiling.Project.MarkLimit.coherent
-- PlanarTiling/LimitMarks.lean
#print axioms PlanarTiling.Project.MarkLimit.marked
#print axioms PlanarTiling.Project.Marked.recenter
#print axioms PlanarTiling.Project.differences_recenter
#print axioms PlanarTiling.Project.marked_closed
-- PlanarTiling/MaximalMarks.lean
#print axioms PlanarTiling.Project.common_radius
#print axioms PlanarTiling.Project.Marked.bound
#print axioms PlanarTiling.Project.max_marks
-- PlanarTiling/SeparateMarks.lean
#print axioms PlanarTiling.Project.Marked.separateMark
#print axioms PlanarTiling.Project.MaxMarks.separate
-- PlanarTiling/MovingTrace.lean
#print axioms PlanarTiling.Project.trace_mem
#print axioms PlanarTiling.Project.trace_step
-- PlanarTiling/TraceOperator.lean
#print axioms PlanarTiling.Project.trace_operator
#print axioms PlanarTiling.Project.trace_survives
#print axioms PlanarTiling.Project.act_nonempty
#print axioms PlanarTiling.Project.zero_of_period
#print axioms PlanarTiling.Project.trace_nonempty
-- PlanarTiling/TraceColumn.lean
#print axioms PlanarTiling.Project.WholeColumns.period
#print axioms PlanarTiling.Project.changed_period
#print axioms PlanarTiling.Project.trace_witness
-- PlanarTiling/MatchingTraces.lean
#print axioms PlanarTiling.Project.matching_traces
#print axioms PlanarTiling.Project.matching_vertical
#print axioms PlanarTiling.Project.separate_of_one
-- PlanarTiling/LocalImages.lean
#print axioms PlanarTiling.Project.LocalImages.flc
#print axioms PlanarTiling.Project.local_of_fixed
#print axioms PlanarTiling.Project.lamp_recenter
#print axioms PlanarTiling.Project.anchor_support
-- PlanarTiling/TraceTest.lean
#print axioms PlanarTiling.Project.fixed_of_paired
#print axioms PlanarTiling.Project.images_of_traces
-- PlanarTiling/MarkedComplexity.lean
#print axioms PlanarTiling.Project.coherent_motion
#print axioms PlanarTiling.Project.marked_flc
-- PlanarTiling/DirectionalTest.lean
#print axioms PlanarTiling.Project.Handles.paired
#print axioms PlanarTiling.Project.Handles.images
-- PlanarTiling/DirectionFactors.lean
#print axioms PlanarTiling.Project.select_direction
#print axioms PlanarTiling.Project.vertical_direction
#print axioms PlanarTiling.Project.direction_factors
#print axioms PlanarTiling.Project.Handles.with_vertical
-- PlanarTiling/ProductClosure.lean
#print axioms PlanarTiling.Shift.product_zero_config
#print axioms PlanarTiling.Shift.ProductZero.operator
#print axioms PlanarTiling.Shift.product_of_piece
#print axioms PlanarTiling.Shift.ProductZero.add
#print axioms PlanarTiling.Shift.product_sum
-- PlanarTiling/LocalDifferences.lean
#print axioms PlanarTiling.Shift.local_delta
#print axioms PlanarTiling.Shift.local_piece
#print axioms PlanarTiling.Shift.Limited.piece
#print axioms PlanarTiling.Shift.conv_local_delta
#print axioms PlanarTiling.Shift.Solves.difference
#print axioms PlanarTiling.Shift.Solves.piece
#print axioms PlanarTiling.Shift.product_after_delta
-- PlanarTiling/MarkedProduct.lean
#print axioms PlanarTiling.Project.tag_eq_part
#print axioms PlanarTiling.Project.marked_product
#print axioms PlanarTiling.Project.sum_tags
#print axioms PlanarTiling.Project.product_with_flc_projection
-- PlanarTiling/SingleProduct.lean
#print axioms PlanarTiling.Project.single_product
#print axioms PlanarTiling.Project.initial_of_flc
-- PlanarTiling/ProjectionPeriod.lean
#print axioms PlanarTiling.Project.ProjectionPeriod.first
#print axioms PlanarTiling.Project.ProjectionPeriod.second
#print axioms PlanarTiling.Project.A_of_projection_period
-- PlanarTiling/MassBound.lean
#print axioms PlanarTiling.LineMass.Bound.nonneg
#print axioms PlanarTiling.LineMass.Bound.shift
#print axioms PlanarTiling.LineMass.Bound.sub
#print axioms PlanarTiling.LineMass.Tame.bdd
#print axioms PlanarTiling.LineMass.Tame.shift
#print axioms PlanarTiling.LineMass.Tame.sub
#print axioms PlanarTiling.LineMass.bounded_finsum
-- PlanarTiling/IntervalMass.lean
#print axioms PlanarTiling.LineMass.span_norm
#print axioms PlanarTiling.LineMass.span_dist
#print axioms PlanarTiling.LineMass.span_eq
#print axioms PlanarTiling.LineMass.finite_charge
#print axioms PlanarTiling.LineMass.charge_le
#print axioms PlanarTiling.LineMass.charge_add
#print axioms PlanarTiling.LineMass.charge_self
#print axioms PlanarTiling.LineMass.charge_sub
#print axioms PlanarTiling.LineMass.charge_shift
-- PlanarTiling/LineDensity.lean
#print axioms PlanarTiling.LineMass.mean_boundary
#print axioms PlanarTiling.LineMass.mean_scale
#print axioms PlanarTiling.LineMass.scale_bdd
#print axioms PlanarTiling.LineMass.Tame.short
#print axioms PlanarTiling.LineMass.Tame.units
#print axioms PlanarTiling.LineMass.Tame.density_shift
#print axioms PlanarTiling.LineMass.density_sub
#print axioms PlanarTiling.LineMass.density_zero
-- PlanarTiling/PeriodicMass.lean
#print axioms PlanarTiling.LineMass.residue_period
#print axioms PlanarTiling.LineMass.residue_bdd
#print axioms PlanarTiling.LineMass.density_periodic
-- PlanarTiling/MassSum.lean
#print axioms PlanarTiling.LineMass.tame_zero
#print axioms PlanarTiling.LineMass.Tame.add
#print axioms PlanarTiling.LineMass.density_add
#print axioms PlanarTiling.LineMass.tame_sum
#print axioms PlanarTiling.LineMass.density_sum
#print axioms PlanarTiling.LineMass.integral_charge
-- PlanarTiling/MassColumns.lean
#print axioms PlanarTiling.LineMass.real_lamp
#print axioms PlanarTiling.LineMass.support_real
#print axioms PlanarTiling.LineMass.tame_cover
#print axioms PlanarTiling.LineMass.Bound.row
#print axioms PlanarTiling.LineMass.Tame.row
#print axioms PlanarTiling.LineMass.tame_piece
-- PlanarTiling/PositiveRates.lean
#print axioms PlanarTiling.LineMass.light_nonneg
#print axioms PlanarTiling.LineMass.charge_hit
#print axioms PlanarTiling.LineMass.density_nat
#print axioms PlanarTiling.LineMass.positive_rate
#print axioms PlanarTiling.LineMass.rate_support
-- PlanarTiling/BoundedRates.lean
#print axioms PlanarTiling.LineMass.sum_units_le
#print axioms PlanarTiling.LineMass.rate_nonneg
#print axioms PlanarTiling.LineMass.tame_rate
-- PlanarTiling/SimpleLength.lean
#print axioms PlanarTiling.LineMass.split_length
#print axioms PlanarTiling.LineMass.weighted_length
-- PlanarTiling/ClippedLength.lean
#print axioms PlanarTiling.LineMass.pushed_meas
#print axioms PlanarTiling.LineMass.push_real
#print axioms PlanarTiling.LineMass.push_bounded
#print axioms PlanarTiling.LineMass.cut_le
#print axioms PlanarTiling.LineMass.cut_support
#print axioms PlanarTiling.LineMass.clip_eq
-- PlanarTiling/WindowMean.lean
#print axioms PlanarTiling.LineMass.cut_radius
#print axioms PlanarTiling.LineMass.cut_finite
#print axioms PlanarTiling.LineMass.boundary_bdd
#print axioms PlanarTiling.LineMass.sample_eq
#print axioms PlanarTiling.LineMass.sample_bdd
#print axioms PlanarTiling.LineMass.sample_mean
-- PlanarTiling/WeightedSections.lean
#print axioms PlanarTiling.LineMass.sample_identity
#print axioms PlanarTiling.LineMass.section_rates
-- PlanarTiling/RateEquation.lean
#print axioms PlanarTiling.LineMass.footprint_kernel
#print axioms PlanarTiling.LineMass.column_equation
#print axioms PlanarTiling.LineMass.rate_equation
-- PlanarTiling/LineDifferences.lean
#print axioms PlanarTiling.LineMass.jump_zero
#print axioms PlanarTiling.LineMass.jump_period
#print axioms PlanarTiling.LineMass.jump_sub
#print axioms PlanarTiling.LineMass.jump_comm
#print axioms PlanarTiling.LineMass.steps_empty
#print axioms PlanarTiling.LineMass.steps_insert
#print axioms PlanarTiling.LineMass.steps_comm
#print axioms PlanarTiling.LineMass.split_steps
#print axioms PlanarTiling.LineMass.steps_sub
#print axioms PlanarTiling.LineMass.steps_zero
#print axioms PlanarTiling.LineMass.steps_period
#print axioms PlanarTiling.LineMass.Tame.jump
#print axioms PlanarTiling.LineMass.tame_steps
-- PlanarTiling/PeriodRelation.lean
#print axioms PlanarTiling.LineMass.related_refl
#print axioms PlanarTiling.LineMass.Related.symm
#print axioms PlanarTiling.LineMass.Related.trans
#print axioms PlanarTiling.LineMass.Related.common
#print axioms PlanarTiling.LineMass.related_multiple
#print axioms PlanarTiling.LineMass.square_jump
#print axioms PlanarTiling.LineMass.common_jump
-- PlanarTiling/NormalizeSteps.lean
#print axioms PlanarTiling.LineMass.Reduced.mono
#print axioms PlanarTiling.LineMass.Reduced.insert
#print axioms PlanarTiling.LineMass.soluble_zero
#print axioms PlanarTiling.LineMass.soluble_positive
#print axioms PlanarTiling.LineMass.soluble_step
-- PlanarTiling/SparseOrbit.lean
#print axioms PlanarTiling.LineMass.sparse_zero
#print axioms PlanarTiling.LineMass.Sparse.add
#print axioms PlanarTiling.LineMass.sparse_sum
#print axioms PlanarTiling.LineMass.orbit_injective
#print axioms PlanarTiling.LineMass.periodic_sparse
-- PlanarTiling/FinalValues.lean
#print axioms PlanarTiling.LineMass.ray_succ
#print axioms PlanarTiling.LineMass.ray_forward
#print axioms PlanarTiling.LineMass.jump_telescope
#print axioms PlanarTiling.LineMass.Sparse.settle
#print axioms PlanarTiling.LineMass.FinalValues.period
#print axioms PlanarTiling.LineMass.FinalValues.bound
#print axioms PlanarTiling.LineMass.FinalValues.integral
#print axioms PlanarTiling.LineMass.FinalValues.finite
-- PlanarTiling/TameLimits.lean
#print axioms PlanarTiling.LineMass.level_finite
#print axioms PlanarTiling.LineMass.tame_finite_values
#print axioms PlanarTiling.LineMass.FinalValues.tame
#print axioms PlanarTiling.LineMass.FinalValues.jump
#print axioms PlanarTiling.LineMass.FinalValues.steps
#print axioms PlanarTiling.LineMass.final_zero
-- PlanarTiling/PeriodicDecomposition.lean
#print axioms PlanarTiling.LineMass.steps_sum
#print axioms PlanarTiling.LineMass.Expansion.sparse
#print axioms PlanarTiling.LineMass.assemble_values
#print axioms PlanarTiling.LineMass.decomposition
-- PlanarTiling/FiniteDensities.lean
#print axioms PlanarTiling.LineMass.density_list
#print axioms PlanarTiling.LineMass.finite_choices
#print axioms PlanarTiling.LineMass.finite_densities
-- PlanarTiling/DetectionInterval.lean
#print axioms PlanarTiling.LineMass.detect_zero
#print axioms PlanarTiling.LineMass.detection_interval
-- PlanarTiling/HorizontalImages.lean
#print axioms PlanarTiling.LineMass.image_stability
#print axioms PlanarTiling.LineMass.piece_images
#print axioms PlanarTiling.LineMass.finite_rate_support
-- PlanarTiling/ColumnProduct.lean
#print axioms PlanarTiling.LineMass.real_delta
#print axioms PlanarTiling.LineMass.tame_delta
#print axioms PlanarTiling.LineMass.row_vertical
#print axioms PlanarTiling.LineMass.row_solvable
#print axioms PlanarTiling.LineMass.split_product
-- PlanarTiling/RateProduct.lean
#print axioms PlanarTiling.LineMass.rate_delta
#print axioms PlanarTiling.LineMass.terminal_law
#print axioms PlanarTiling.LineMass.RateLaw.remove
#print axioms PlanarTiling.LineMass.RateLaw.remove_piece
#print axioms PlanarTiling.LineMass.initial_rate
#print axioms PlanarTiling.LineMass.projection_expansion
-- PlanarTiling/PositiveExpansion.lean
#print axioms PlanarTiling.LineMass.FinalValues.nonneg
#print axioms PlanarTiling.LineMass.Expansion.support_subset
#print axioms PlanarTiling.LineMass.Expansion.one_period
#print axioms PlanarTiling.LineMass.flc_forces_ratio
#print axioms PlanarTiling.LineMass.Expansion.period_of_flc
-- PlanarTiling/EssentialPeriods.lean
#print axioms PlanarTiling.LineMass.dense_periods
#print axioms PlanarTiling.LineMass.binary_dense
-- PlanarTiling/IrrationalConst.lean
#print axioms PlanarTiling.LineMass.countable_constant
#print axioms PlanarTiling.LineMass.two_period_constant
-- PlanarTiling/ConvolutionValues.lean
#print axioms PlanarTiling.LineMass.local_formula
#print axioms PlanarTiling.LineMass.convolution_values
#print axioms PlanarTiling.LineMass.constant_rate
-- PlanarTiling/SeparateRates.lean
#print axioms PlanarTiling.LineMass.difference_constant
#print axioms PlanarTiling.LineMass.steps_constant
#print axioms PlanarTiling.LineMass.constant_predecessor
#print axioms PlanarTiling.LineMass.remove_steps
#print axioms PlanarTiling.LineMass.Expansion.individual
-- PlanarTiling/RationalWeights.lean
#print axioms PlanarTiling.LineMass.normalize_additive
#print axioms PlanarTiling.LineMass.map_finite_sum
#print axioms PlanarTiling.LineMass.map_constant
#print axioms PlanarTiling.LineMass.map_charge
#print axioms PlanarTiling.LineMass.finite_periodic_range
#print axioms PlanarTiling.LineMass.map_tame
-- PlanarTiling/RationalPeriods.lean
#print axioms PlanarTiling.LineMass.constant_positive
#print axioms PlanarTiling.LineMass.rational_multiple
#print axioms PlanarTiling.LineMass.period_ratio_real
#print axioms PlanarTiling.LineMass.Expansion.period_of_indicator
-- PlanarTiling/PeriodicProjection.lean
#print axioms PlanarTiling.LineMass.indicator_equation
#print axioms PlanarTiling.LineMass.support_period
#print axioms PlanarTiling.LineMass.projection_period
-- PlanarTiling/MainTheorems.lean
#print axioms PlanarTiling.theoremA
#print axioms PlanarTiling.problem209
#print axioms PlanarTiling.common_period
#print axioms PlanarTiling.proposition13
#print axioms PlanarTiling.min_max_rank
#print axioms PlanarTiling.min_max_dimension
#print axioms PlanarTiling.main_results
#print axioms PlanarTiling.periodic_cosets_from_sum
-- PlanarTiling/UnitFrame.lean
#print axioms PlanarTiling.positive_length
#print axioms PlanarTiling.unit_frame
#print axioms PlanarTiling.OrthogonalMap.inv
#print axioms PlanarTiling.Presentation.orthogonal_axes
-- PlanarTiling/GroupedCosets.lean
#print axioms PlanarTiling.Change.period_image
#print axioms PlanarTiling.Change.map_lattice
#print axioms PlanarTiling.Presentation.two_axes
#print axioms PlanarTiling.Presentation.grouped_sets
#print axioms PlanarTiling.Presentation.Realizes.axes
-- PlanarTiling/CoordinateForms.lean
#print axioms PlanarTiling.theoremA_axes
#print axioms PlanarTiling.theoremB_axes
#print axioms PlanarTiling.shearPoint_injective
#print axioms PlanarTiling.integer_coordinates
#print axioms PlanarTiling.proposition131
-- PlanarTiling/CommonSublattice.lean
#print axioms PlanarTiling.into_rationalSpan
#print axioms PlanarTiling.rationalSpan_mono
#print axioms PlanarTiling.clear_lattices
#print axioms PlanarTiling.common_sublattice
#print axioms PlanarTiling.cosets_period
#print axioms PlanarTiling.full_of_commensurable
-- PlanarTiling/ClassMinimum.lean
#print axioms PlanarTiling.star_many_classes
#print axioms PlanarTiling.Presentation.Realizes.cosets_eq
#print axioms PlanarTiling.star_min_classes
-- PlanarTiling/PeriodicAE.lean
#print axioms PlanarTiling.exact_periodic_target
#print axioms PlanarTiling.lemma121_ae
-- PlanarTiling/ProjectionFLC.lean
#print axioms PlanarTiling.cyclic_line
#print axioms PlanarTiling.flc_of_residues
#print axioms PlanarTiling.Presentation.Realizes.axis_projection
#print axioms PlanarTiling.proposition104
-- PlanarTiling/LateralCount.lean
#print axioms PlanarTiling.Project.Repeats.flc
#print axioms PlanarTiling.Project.tame_light
#print axioms PlanarTiling.Project.Repeats.light_period
#print axioms PlanarTiling.Project.Related_ratio
#print axioms PlanarTiling.Project.count_ratio
-- PlanarTiling/LateralSum.lean
#print axioms PlanarTiling.Project.GraphCover.total
#print axioms PlanarTiling.Project.indicator_equation_at
-- PlanarTiling/LateralGraph.lean
#print axioms PlanarTiling.Project.nonvertical
#print axioms PlanarTiling.Project.slant_cont
#print axioms PlanarTiling.Project.transverse_eval
#print axioms PlanarTiling.Project.slant_iff
#print axioms PlanarTiling.Project.site_iff
#print axioms PlanarTiling.Project.slant_local
#print axioms PlanarTiling.Project.slant_repeats
-- PlanarTiling/ObliqueCover.lean
#print axioms PlanarTiling.Project.cross_meas
#print axioms PlanarTiling.Project.in_cross
#print axioms PlanarTiling.Project.inverse_site
#print axioms PlanarTiling.Project.shifted_mem
#print axioms PlanarTiling.Project.oblique_partition
#print axioms PlanarTiling.Project.oblique_total
-- PlanarTiling/FootCongruence.lean
#print axioms PlanarTiling.Project.change_ae
#print axioms PlanarTiling.Project.height_ae
#print axioms PlanarTiling.Project.foot_ae
#print axioms PlanarTiling.Project.touch_ae
#print axioms PlanarTiling.Project.block_ae
#print axioms PlanarTiling.Project.isolated_ae
#print axioms PlanarTiling.Project.component_ae
#print axioms PlanarTiling.Project.some_ae
#print axioms PlanarTiling.Project.uniform_ae
-- PlanarTiling/ProjectedSteps.lean
#print axioms PlanarTiling.Project.projected_step_borel
#print axioms PlanarTiling.Project.lemma84
#print axioms PlanarTiling.Project.lemma84_period
-- PlanarTiling/MeasurableColumns.lean
#print axioms PlanarTiling.Project.large_ae
#print axioms PlanarTiling.Project.lemma81_ae
#print axioms PlanarTiling.Project.lemma82_ae
#print axioms PlanarTiling.Project.cor83_ae
-- PlanarTiling/SystemClosure.lean
#print axioms PlanarTiling.Project.recenter_again
#print axioms PlanarTiling.Project.translate_mem
#print axioms PlanarTiling.Project.recenter_limit
#print axioms PlanarTiling.Project.GridMoves.reduce
#print axioms PlanarTiling.Project.all_moves
#print axioms PlanarTiling.Project.AllMoves.meet
-- PlanarTiling/SystemMarks.lean
#print axioms PlanarTiling.Project.best_marks
#print axioms PlanarTiling.Project.BestMarks.separate
#print axioms PlanarTiling.Project.best_flc
#print axioms PlanarTiling.Project.best_product
#print axioms PlanarTiling.Project.system_periodic
-- PlanarTiling/SystemPeriod.lean
#print axioms PlanarTiling.Project.residues_cols
#print axioms PlanarTiling.Project.pull_repeat
#print axioms PlanarTiling.Project.grid_multiple
#print axioms PlanarTiling.Project.grid_system_period
-- PlanarTiling/VagueTests.lean
#print axioms PlanarTiling.Vague.Test.bounded
#print axioms PlanarTiling.Vague.isolate
#print axioms PlanarTiling.Vague.test_at
#print axioms PlanarTiling.Vague.read_at
#print axioms PlanarTiling.Vague.read_injective
#print axioms PlanarTiling.Vague.count_injective
-- PlanarTiling/VagueLimit.lean
#print axioms PlanarTiling.Vague.count_finite
#print axioms PlanarTiling.Vague.matched_count
#print axioms PlanarTiling.Vague.count_limit
#print axioms PlanarTiling.Vague.count_closed
-- PlanarTiling/VagueSystems.lean
#print axioms PlanarTiling.Vague.compact_covers
#print axioms PlanarTiling.Vague.lemma111
#print axioms PlanarTiling.Vague.lemma111_parameter
#print axioms PlanarTiling.Vague.read_finite_sum
#print axioms PlanarTiling.Vague.lemma111_colored
-- PlanarTiling/VagueMatching.lean
#print axioms PlanarTiling.Vague.along_ultrafilters
#print axioms PlanarTiling.Vague.tracks_ultra
#print axioms PlanarTiling.Vague.tracks_congr
#print axioms PlanarTiling.Vague.matches_of_vague
#print axioms PlanarTiling.Vague.vague_iff_tracks
-- PlanarTiling/DiagonalMatch.lean
#print axioms PlanarTiling.Vague.thin_tracks
#print axioms PlanarTiling.Vague.clean_sequence
#print axioms PlanarTiling.Vague.match_and_thin
-- PlanarTiling/VagueDisplacement.lean
#print axioms PlanarTiling.Vague.paint_counts
#print axioms PlanarTiling.Vague.parallel_counts
#print axioms PlanarTiling.Vague.lemma71_sequence
-- PlanarTiling/VagueOrbit.lean
#print axioms PlanarTiling.Vague.read_move
#print axioms PlanarTiling.Vague.read_eq
#print axioms PlanarTiling.Vague.moved_limit
#print axioms PlanarTiling.Vague.orbit_continuous
#print axioms PlanarTiling.Vague.move_copy
#print axioms PlanarTiling.Vague.copy_into
-- PlanarTiling/VagueCompact.lean
#print axioms PlanarTiling.Vague.moved_move
#print axioms PlanarTiling.Vague.orbit_limit
#print axioms PlanarTiling.Vague.hull_as_copies
#print axioms PlanarTiling.Vague.into_iff_copy
-- PlanarTiling/VagueMinimal.lean
#print axioms PlanarTiling.Vague.hull_compact
#print axioms PlanarTiling.Vague.hull_self
#print axioms PlanarTiling.Vague.minimal_iff
#print axioms PlanarTiling.Vague.vague_patch
#print axioms PlanarTiling.Vague.lemma91
-- PlanarTiling/FullTemplates.lean
#print axioms PlanarTiling.sectionBand_iff
#print axioms PlanarTiling.template_mem
#print axioms PlanarTiling.template_rectangles
#print axioms PlanarTiling.template_area
#print axioms PlanarTiling.template_admissible
#print axioms PlanarTiling.lemma41
#print axioms PlanarTiling.lemma42
-- PlanarTiling/LocalVertices.lean
#print axioms PlanarTiling.near_zero_cell
#print axioms PlanarTiling.zero_cell_vertices
#print axioms PlanarTiling.three_vertices
-- PlanarTiling/AffineVertices.lean
#print axioms PlanarTiling.RatPoint.sub
#print axioms PlanarTiling.alpha_proportion
#print axioms PlanarTiling.no_affine_rationalization
-- PlanarTiling/ColumnTrace.lean
#print axioms PlanarTiling.Splice.cut_start
#print axioms PlanarTiling.Splice.Hits.in_slab
#print axioms PlanarTiling.Splice.Hits.in_star
#print axioms PlanarTiling.Splice.hits_unique
#print axioms PlanarTiling.Splice.into_band
#print axioms PlanarTiling.Splice.hit_piece_iff
#print axioms PlanarTiling.Splice.hit_piece_unique
#print axioms PlanarTiling.Splice.sum_exclusive
#print axioms PlanarTiling.Splice.trace_sum
-- PlanarTiling/ColumnWindow.lean
#print axioms PlanarTiling.Splice.right_step
#print axioms PlanarTiling.Splice.right_interval
#print axioms PlanarTiling.Splice.piece_window
-- PlanarTiling/ColumnJumps.lean
#print axioms PlanarTiling.Splice.piece_jumps
#print axioms PlanarTiling.Splice.trace_jumps
#print axioms PlanarTiling.Splice.trace_as_edges
-- PlanarTiling/TraceBalance.lean
#print axioms PlanarTiling.Splice.jump_eq
#print axioms PlanarTiling.Splice.no_jumps
#print axioms PlanarTiling.Splice.trace_difference
-- PlanarTiling/TraceAbscissa.lean
#print axioms PlanarTiling.Splice.residue_period
#print axioms PlanarTiling.Splice.represent_center
#print axioms PlanarTiling.Splice.sample_zero
#print axioms PlanarTiling.Splice.trace_nonempty
#print axioms PlanarTiling.Splice.trace_equal
#print axioms PlanarTiling.Splice.trace_switch
-- PlanarTiling/UncutTiling.lean
#print axioms PlanarTiling.Splice.cut_subset
#print axioms PlanarTiling.Splice.in_cut
#print axioms PlanarTiling.Splice.trace_offset_unique
#print axioms PlanarTiling.Splice.uncut_at
#print axioms PlanarTiling.Splice.template_tilings
-- PlanarTiling/VerticalAtoms.lean
#print axioms PlanarTiling.Splice.countable_span
#print axioms PlanarTiling.Splice.intersection_measurable
#print axioms PlanarTiling.Splice.intersection_volume
#print axioms PlanarTiling.Splice.intersection_iff
#print axioms PlanarTiling.Splice.proj_by_span
-- PlanarTiling/SegmentPartition.lean
#print axioms PlanarTiling.Splice.partition_line
#print axioms PlanarTiling.Splice.match_lengths
-- PlanarTiling/SegmentMeasure.lean
#print axioms PlanarTiling.Splice.projection_measurable
#print axioms PlanarTiling.Splice.vertical_measurable
#print axioms PlanarTiling.Splice.lineMap_measurable
#print axioms PlanarTiling.Splice.vertical_apply
#print axioms PlanarTiling.Splice.shadow_inter
#print axioms PlanarTiling.Splice.Unambiguous.inter
#print axioms PlanarTiling.Splice.match_measures
-- PlanarTiling/TorusConvolution.lean
#print axioms PlanarTiling.Splice.columnMeasure_eq
#print axioms PlanarTiling.Splice.repCentre_spec
#print axioms PlanarTiling.Splice.stripBand_measurable
#print axioms PlanarTiling.Splice.convolve_columns
-- PlanarTiling/LiftSegments.lean
#print axioms PlanarTiling.Splice.vertical_anchor
#print axioms PlanarTiling.Splice.lift_segment
#print axioms PlanarTiling.Splice.unique_segments
#print axioms PlanarTiling.Splice.projected_trace
#print axioms PlanarTiling.Splice.same_shadow
-- PlanarTiling/OneIrrationalCut.lean
#print axioms PlanarTiling.Splice.centres_finite_nonzero
#print axioms PlanarTiling.Splice.columns_convolution_eq
#print axioms PlanarTiling.Splice.lemma32
-- PlanarTiling/CompactAverage.lean
#print axioms PlanarTiling.Carrier.on_compact
#print axioms PlanarTiling.Carrier.swap_cont
#print axioms PlanarTiling.Carrier.continuous_avg
#print axioms PlanarTiling.Carrier.avg_apply
#print axioms PlanarTiling.Carrier.back_apply
#print axioms PlanarTiling.Carrier.weighted_apply
#print axioms PlanarTiling.Carrier.avg_sub
#print axioms PlanarTiling.Carrier.avg_back
#print axioms PlanarTiling.Carrier.avg_weighted
#print axioms PlanarTiling.Carrier.avg_zero
#print axioms PlanarTiling.Carrier.back_zero
#print axioms PlanarTiling.Carrier.weighted_zero
-- PlanarTiling/HaarCancellation.lean
#print axioms PlanarTiling.Carrier.pairing_zero
#print axioms PlanarTiling.Carrier.zero_pairing
#print axioms PlanarTiling.Carrier.pairing_nondegenerate
#print axioms PlanarTiling.Carrier.adjoint
#print axioms PlanarTiling.Carrier.kernel_adjoint
#print axioms PlanarTiling.Carrier.cancel_square
#print axioms PlanarTiling.Carrier.cancel_equal
-- PlanarTiling/CarrierLabels.lean
#print axioms PlanarTiling.Carrier.convolution_read
#print axioms PlanarTiling.Carrier.matches_one
#print axioms PlanarTiling.Carrier.transfer_identity
#print axioms PlanarTiling.Carrier.avg_add
#print axioms PlanarTiling.Carrier.Matches.multiply
-- PlanarTiling/LabelMoments.lean
#print axioms PlanarTiling.Carrier.matches_pow
#print axioms PlanarTiling.Carrier.Matches.integral_eq
#print axioms PlanarTiling.Carrier.labelled_polynomial
-- PlanarTiling/ContinuousLabels.lean
#print axioms PlanarTiling.Carrier.weighted_dist
#print axioms PlanarTiling.Carrier.labelled_continuous
-- PlanarTiling/LabelFibres.lean
#print axioms PlanarTiling.Carrier.push_eq
#print axioms PlanarTiling.Carrier.tent_bounds
#print axioms PlanarTiling.Carrier.tent_continuous
#print axioms PlanarTiling.Carrier.tendsto_level
#print axioms PlanarTiling.Carrier.level_eq
-- PlanarTiling/JordanPieces.lean
#print axioms PlanarTiling.Carrier.jordan_diff
#print axioms PlanarTiling.Carrier.jordan_restrict
#print axioms PlanarTiling.Carrier.real_restrict
#print axioms PlanarTiling.Carrier.imag_restrict
#print axioms PlanarTiling.Carrier.ae_on_carrier
#print axioms PlanarTiling.Carrier.jordan_carrier
#print axioms PlanarTiling.Carrier.jordan_event
-- PlanarTiling/ComplexConvolution.lean
#print axioms PlanarTiling.Carrier.signed_zero
#print axioms PlanarTiling.Carrier.parts_zero
#print axioms PlanarTiling.Carrier.signed_level
#print axioms PlanarTiling.Carrier.parts_level
-- PlanarTiling/ExtendCarrier.lean
#print axioms PlanarTiling.Carrier.extend_sum
#print axioms PlanarTiling.Carrier.extend_labels
-- PlanarTiling/SignedCarriers.lean
#print axioms PlanarTiling.Carrier.carrier_preimage
#print axioms PlanarTiling.Carrier.compatible_on
#print axioms PlanarTiling.Carrier.signed_carriers
-- PlanarTiling/CarrierSeparation.lean
#print axioms PlanarTiling.Carrier.push_carrier
#print axioms PlanarTiling.Carrier.lemma31
-- PlanarTiling/TemplateConvolution.lean
#print axioms PlanarTiling.Splice.eq31
-- PlanarTiling/ComplexWindow.lean
#print axioms PlanarTiling.Frequency.finite_sum
#print axioms PlanarTiling.Frequency.sum_sub
#print axioms PlanarTiling.Frequency.sum_shift
#print axioms PlanarTiling.Frequency.Constant.shift
#print axioms PlanarTiling.Frequency.Constant.sub
#print axioms PlanarTiling.Frequency.subtract_local
#print axioms PlanarTiling.Frequency.shifted_support
#print axioms PlanarTiling.Frequency.shift_local
-- PlanarTiling/ComplexUnique.lean
#print axioms PlanarTiling.Frequency.Kernel.bdd
#print axioms PlanarTiling.Frequency.Kernel.bound
#print axioms PlanarTiling.Frequency.interval_zero
#print axioms PlanarTiling.Frequency.no_hole
#print axioms PlanarTiling.Frequency.uniform_centres
-- PlanarTiling/WindowDimension.lean
#print axioms PlanarTiling.Frequency.Controlled.add
#print axioms PlanarTiling.Frequency.Controlled.scale
#print axioms PlanarTiling.Frequency.Constant.add
#print axioms PlanarTiling.Frequency.Constant.scale
#print axioms PlanarTiling.Frequency.mem_solutions
#print axioms PlanarTiling.Frequency.finite_solutions
-- PlanarTiling/MinimalWindows.lean
#print axioms PlanarTiling.Frequency.move_apply
#print axioms PlanarTiling.Frequency.move_comp
#print axioms PlanarTiling.Frequency.move_zero
#print axioms PlanarTiling.Frequency.block_in
#print axioms PlanarTiling.Frequency.block_mono
#print axioms PlanarTiling.Frequency.minima_le
#print axioms PlanarTiling.Frequency.wide_span
-- PlanarTiling/TwinWindows.lean
#print axioms PlanarTiling.Frequency.relative_subset
#print axioms PlanarTiling.Frequency.relative_maps
#print axioms PlanarTiling.Frequency.twin_start
-- PlanarTiling/CosetContainment.lean
#print axioms PlanarTiling.Frequency.iterate_move
#print axioms PlanarTiling.Frequency.periodic_window
#print axioms PlanarTiling.Frequency.finite_grid
-- PlanarTiling/PowerMode.lean
#print axioms PlanarTiling.Frequency.Mode.nz
#print axioms PlanarTiling.Frequency.Mode.orbit
#print axioms PlanarTiling.Frequency.Mode.norm_one
#print axioms PlanarTiling.Frequency.no_chain
-- PlanarTiling/BoundedSpectrum.lean
#print axioms PlanarTiling.Frequency.simple_kernel
#print axioms PlanarTiling.Frequency.general_is_simple
#print axioms PlanarTiling.Frequency.mode_of_eigen
#print axioms PlanarTiling.Frequency.spectrum_finite
#print axioms PlanarTiling.Frequency.unit_spectrum
#print axioms PlanarTiling.Frequency.split_spectrum
-- PlanarTiling/GridSpectrum.lean
#print axioms PlanarTiling.Frequency.grid_local
#print axioms PlanarTiling.Frequency.grid_shift
#print axioms PlanarTiling.Frequency.move_solution
#print axioms PlanarTiling.Frequency.decompose
#print axioms PlanarTiling.Frequency.finite_frequencies
#print axioms PlanarTiling.Frequency.lemma101
-- PlanarTiling/EssentialKernel.lean
#print axioms PlanarTiling.Frequency.constant_congr
#print axioms PlanarTiling.Frequency.kernel_version
#print axioms PlanarTiling.Frequency.lemma101_ae
-- PlanarTiling/PrimeResidue.lean
#print axioms PlanarTiling.Frequency.int_jacobson
#print axioms PlanarTiling.Frequency.field_prime
#print axioms PlanarTiling.Frequency.residue_field
-- PlanarTiling/ReduceScalars.lean
#print axioms PlanarTiling.Frequency.red_eq
#print axioms PlanarTiling.Frequency.red_zero
#print axioms PlanarTiling.Frequency.red_one
#print axioms PlanarTiling.Frequency.red_add
#print axioms PlanarTiling.Frequency.red_mul
#print axioms PlanarTiling.Frequency.red_sum
#print axioms PlanarTiling.Frequency.red_ne
#print axioms PlanarTiling.Frequency.integer_power_mem
-- PlanarTiling/RowWitness.lean
#print axioms PlanarTiling.Frequency.forced_span
#print axioms PlanarTiling.Frequency.scalar_witness
-- PlanarTiling/RowTransfer.lean
#print axioms PlanarTiling.Frequency.transfer_library
#print axioms PlanarTiling.Frequency.transfer_rows
-- PlanarTiling/DilatedRelations.lean
#print axioms PlanarTiling.Frequency.ring_char
#print axioms PlanarTiling.Frequency.stencil_apply
#print axioms PlanarTiling.Frequency.stencil_pow
#print axioms PlanarTiling.Frequency.ae_stencil
#print axioms PlanarTiling.Frequency.dilations
-- PlanarTiling/WrappedMode.lean
#print axioms PlanarTiling.Frequency.Mode.wrap_formula
#print axioms PlanarTiling.Frequency.Mode.range_mem
#print axioms PlanarTiling.Frequency.specialize_relation
#print axioms PlanarTiling.Frequency.fold_relation
-- PlanarTiling/CommonRelation.lean
#print axioms PlanarTiling.Frequency.finite_choice
#print axioms PlanarTiling.Frequency.row_reduction
#print axioms PlanarTiling.Frequency.common_relation
-- PlanarTiling/MovingOffsets.lean
#print axioms PlanarTiling.Frequency.Apart.neg
#print axioms PlanarTiling.Frequency.slide_difference
#print axioms PlanarTiling.Frequency.avoid_collision
#print axioms PlanarTiling.Frequency.offset_limits
-- PlanarTiling/FiniteEncoding.lean
#print axioms PlanarTiling.Frequency.separate_nonzero
#print axioms PlanarTiling.Frequency.encode
#print axioms PlanarTiling.Frequency.measurable_code
-- PlanarTiling/ComplexSeparation.lean
#print axioms PlanarTiling.Frequency.separate_codes
#print axioms PlanarTiling.Frequency.separate_complex
-- PlanarTiling/ModeRigidity.lean
#print axioms PlanarTiling.Frequency.shifted_ball
#print axioms PlanarTiling.Frequency.mode_on_ball
#print axioms PlanarTiling.Frequency.mode_rigidity
-- PlanarTiling/RefineGrid.lean
#print axioms PlanarTiling.Frequency.line_injective
#print axioms PlanarTiling.Frequency.line_local
#print axioms PlanarTiling.Frequency.Apart.unique
#print axioms PlanarTiling.Frequency.refine_grid
-- PlanarTiling/IndicatorComb.lean
#print axioms PlanarTiling.Frequency.lit_support
#print axioms PlanarTiling.Frequency.lit_kernel
#print axioms PlanarTiling.Frequency.comb_mode
#print axioms PlanarTiling.Frequency.comb_window
#print axioms PlanarTiling.Frequency.comb_palette
#print axioms PlanarTiling.Frequency.comb_measurable
-- PlanarTiling/CosetContribution.lean
#print axioms PlanarTiling.Frequency.line_sum
#print axioms PlanarTiling.Frequency.mode_line
#print axioms PlanarTiling.Frequency.sum_rows
#print axioms PlanarTiling.Frequency.split_grid
#print axioms PlanarTiling.Frequency.mode_formula
#print axioms PlanarTiling.Frequency.active_comb
-- PlanarTiling/CountComb.lean
#print axioms PlanarTiling.Frequency.lift_light
#print axioms PlanarTiling.Frequency.lift_sum
#print axioms PlanarTiling.Frequency.lift_constant
#print axioms PlanarTiling.Frequency.line_repeats
#print axioms PlanarTiling.Frequency.unit_charge
#print axioms PlanarTiling.Frequency.comb_nat
#print axioms PlanarTiling.Frequency.integer_ratio
-- PlanarTiling/ModeAverage.lean
#print axioms PlanarTiling.Frequency.avg_mode_zero
#print axioms PlanarTiling.Frequency.avg_sum_zero
#print axioms PlanarTiling.Frequency.coefficient_active
#print axioms PlanarTiling.Frequency.average_or_integer
-- PlanarTiling/SeparateCosets.lean
#print axioms PlanarTiling.Frequency.Separate.nonzero_mean
#print axioms PlanarTiling.Frequency.mode_constant_line
#print axioms PlanarTiling.Frequency.combine_lines
#print axioms PlanarTiling.Frequency.separate
#print axioms PlanarTiling.Frequency.lemma102
-- PlanarTiling/NullCosets.lean
#print axioms PlanarTiling.Frequency.lit_congr
#print axioms PlanarTiling.Frequency.lemma102_ae
-- PlanarTiling/RepeatedStep.lean
#print axioms PlanarTiling.Frequency.diff_zero
#print axioms PlanarTiling.Frequency.diff_next
#print axioms PlanarTiling.Frequency.diff_tame
#print axioms PlanarTiling.Frequency.diff_bdd
#print axioms PlanarTiling.Frequency.diff_period
#print axioms PlanarTiling.Frequency.diff_solution
#print axioms PlanarTiling.Frequency.lift_control
#print axioms PlanarTiling.Frequency.lift_support
-- PlanarTiling/RecoverGrid.lean
#print axioms PlanarTiling.Frequency.grid_move
#print axioms PlanarTiling.Frequency.outside_constant
#print axioms PlanarTiling.Frequency.recover_one
#print axioms PlanarTiling.Frequency.recover_grid
#print axioms PlanarTiling.Frequency.change_grid
-- PlanarTiling/AlongOrbit.lean
#print axioms PlanarTiling.Frequency.trace_bdd
#print axioms PlanarTiling.Frequency.along_bdd
#print axioms PlanarTiling.Frequency.along_periodic
#print axioms PlanarTiling.Frequency.along_diff
#print axioms PlanarTiling.Frequency.along_zero
#print axioms PlanarTiling.Frequency.along_nonneg
-- PlanarTiling/OrbitMass.lean
#print axioms PlanarTiling.Frequency.orbit_sum_bound
#print axioms PlanarTiling.Frequency.second_period_zero
#print axioms PlanarTiling.Frequency.diff_zero_mean
-- PlanarTiling/ZeroMeanNorm.lean
#print axioms PlanarTiling.Frequency.normRow_bdd
#print axioms PlanarTiling.Frequency.Negligible.shift
#print axioms PlanarTiling.Frequency.Negligible.scale
#print axioms PlanarTiling.Frequency.Negligible.sub
#print axioms PlanarTiling.Frequency.negligible_diff
#print axioms PlanarTiling.Frequency.Negligible.mode_zero
-- PlanarTiling/MeanDetection.lean
#print axioms PlanarTiling.Frequency.eliminate_mode
#print axioms PlanarTiling.Frequency.finite_detection
#print axioms PlanarTiling.Frequency.detect_solution
-- PlanarTiling/RecoverSupport.lean
#print axioms PlanarTiling.Frequency.ratio_related
#print axioms PlanarTiling.Frequency.zero_covered
#print axioms PlanarTiling.Frequency.diff_covered
#print axioms PlanarTiling.Frequency.lemma103
-- PlanarTiling/UnitMass.lean
#print axioms PlanarTiling.Frequency.UnitMass.control
#print axioms PlanarTiling.Frequency.interval_bound
#print axioms PlanarTiling.Frequency.UnitMass.tame
-- PlanarTiling/PositiveAtoms.lean
#print axioms PlanarTiling.Frequency.atom_nonneg
#print axioms PlanarTiling.Frequency.atom_support
#print axioms PlanarTiling.Frequency.atom_unit
#print axioms PlanarTiling.Frequency.atom_tame
-- PlanarTiling/AtomicIntegral.lean
#print axioms PlanarTiling.Frequency.atomic_integral
#print axioms PlanarTiling.Frequency.indicator_integral
#print axioms PlanarTiling.Frequency.weighted_integral
#print axioms PlanarTiling.Frequency.lemma103_measure
-- PlanarTiling/PolarWeights.lean
#print axioms PlanarTiling.Frequency.polar_norm
#print axioms PlanarTiling.Frequency.polar_support
#print axioms PlanarTiling.Frequency.polar_control
#print axioms PlanarTiling.Frequency.IntegralConstant.weights
#print axioms PlanarTiling.Frequency.IntegralConstant.change
#print axioms PlanarTiling.Frequency.polar_restrict
-- PlanarTiling/IntegralCosets.lean
#print axioms PlanarTiling.Frequency.lemma101_measure
#print axioms PlanarTiling.Frequency.lemma101_table
#print axioms PlanarTiling.Frequency.lemma102_measure
-- PlanarTiling/LocalVariation.lean
#print axioms PlanarTiling.Frequency.total_finite
#print axioms PlanarTiling.Frequency.total_atom
#print axioms PlanarTiling.Frequency.total_jump
#print axioms PlanarTiling.Frequency.signedDiff_eq
-- PlanarTiling/MeasureRecovery.lean
#print axioms PlanarTiling.Frequency.total_single
#print axioms PlanarTiling.Frequency.signed_support_eq
#print axioms PlanarTiling.Frequency.support_signedDiff
#print axioms PlanarTiling.Frequency.lemma103_integral
-- PlanarTiling/TestSpaces.lean
#print axioms PlanarTiling.Distribution.Smooth.diff
#print axioms PlanarTiling.Distribution.On.zero
#print axioms PlanarTiling.Distribution.On.mono
#print axioms PlanarTiling.Distribution.On.add
#print axioms PlanarTiling.Distribution.On.sub
#print axioms PlanarTiling.Distribution.On.scale
#print axioms PlanarTiling.Distribution.test_smooth
#print axioms PlanarTiling.Distribution.Smooth.deriv
#print axioms PlanarTiling.Distribution.On.deriv
#print axioms PlanarTiling.Distribution.derivative_test
#print axioms PlanarTiling.Distribution.derivative_apply
-- PlanarTiling/TestShifts.lean
#print axioms PlanarTiling.Distribution.trans_zero
#print axioms PlanarTiling.Distribution.trans_add
#print axioms PlanarTiling.Distribution.Smooth.translated
#print axioms PlanarTiling.Distribution.On.translated
#print axioms PlanarTiling.Distribution.partial_trans
#print axioms PlanarTiling.Distribution.partial_sub
#print axioms PlanarTiling.Distribution.Smooth.second
#print axioms PlanarTiling.Distribution.partial_comm
#print axioms PlanarTiling.Distribution.testD_comm
#print axioms PlanarTiling.Distribution.derivative_comm
#print axioms PlanarTiling.Distribution.pair_eq
#print axioms PlanarTiling.Distribution.pair_sub
#print axioms PlanarTiling.Distribution.pair_deriv
-- PlanarTiling/TestOrder.lean
#print axioms PlanarTiling.Distribution.Jet.bound
#print axioms PlanarTiling.Distribution.Jet.increase
#print axioms PlanarTiling.Distribution.Jet.lower
#print axioms PlanarTiling.Distribution.Jet.truncate
#print axioms PlanarTiling.Distribution.pair_scale
#print axioms PlanarTiling.Distribution.pair_add
#print axioms PlanarTiling.Distribution.direction_split
#print axioms PlanarTiling.Distribution.pair_direction
#print axioms PlanarTiling.Distribution.Regular.dX
#print axioms PlanarTiling.Distribution.Regular.dY
-- PlanarTiling/TestError.lean
#print axioms PlanarTiling.Distribution.Smooth.error_smooth
#print axioms PlanarTiling.Distribution.partial_error
#print axioms PlanarTiling.Distribution.gradient_lipschitz
#print axioms PlanarTiling.Distribution.error_bound
#print axioms PlanarTiling.Distribution.error_jet
-- PlanarTiling/PairEstimate.lean
#print axioms PlanarTiling.Distribution.test_buffer
#print axioms PlanarTiling.Distribution.test_move
#print axioms PlanarTiling.Distribution.pair_error_bound
#print axioms PlanarTiling.Distribution.pair_expansion
#print axioms PlanarTiling.Distribution.pair_dir_continuous
#print axioms PlanarTiling.Distribution.pair_continuous
-- PlanarTiling/DistributionIdentity.lean
#print axioms PlanarTiling.Distribution.LocalZero.subtract
#print axioms PlanarTiling.Distribution.LocalZero.test
#print axioms PlanarTiling.Distribution.LocalZero.balance
#print axioms PlanarTiling.Distribution.LocalZero.deriv
-- PlanarTiling/TwoDistributions.lean
#print axioms PlanarTiling.Distribution.unit_bound
#print axioms PlanarTiling.Distribution.small_periods
#print axioms PlanarTiling.Distribution.lemmaA1_two
-- PlanarTiling/DualDirection.lean
#print axioms PlanarTiling.Distribution.gen_apply
#print axioms PlanarTiling.Distribution.gen_comm
#print axioms PlanarTiling.Distribution.gen_pair
#print axioms PlanarTiling.Distribution.gen_components
#print axioms PlanarTiling.Distribution.gen_sub
#print axioms PlanarTiling.Distribution.gen_scale
#print axioms PlanarTiling.Distribution.Regular.add
#print axioms PlanarTiling.Distribution.Regular.scale
#print axioms PlanarTiling.Distribution.Regular.generator
#print axioms PlanarTiling.Distribution.Regular.power
-- PlanarTiling/LinePairing.lean
#print axioms PlanarTiling.Distribution.ray_pair_deriv
#print axioms PlanarTiling.Distribution.chain_jet
-- PlanarTiling/JetTaylor.lean
#print axioms PlanarTiling.Distribution.coef_succ
#print axioms PlanarTiling.Distribution.path_deriv
#print axioms PlanarTiling.Distribution.path_end
#print axioms PlanarTiling.Distribution.chain_bound
-- PlanarTiling/PairTaylor.lean
#print axioms PlanarTiling.Distribution.pair_combination
#print axioms PlanarTiling.Distribution.power_bound
#print axioms PlanarTiling.Distribution.jetSum_pair
#print axioms PlanarTiling.Distribution.pair_taylor
-- PlanarTiling/SmallTaylor.lean
#print axioms PlanarTiling.Distribution.power_scale
#print axioms PlanarTiling.Distribution.small_taylor
#print axioms PlanarTiling.Distribution.jet_identity
#print axioms PlanarTiling.Distribution.LocalZero.moments
-- PlanarTiling/DirectionalProduct.lean
#print axioms PlanarTiling.Distribution.firstOrder_comm
#print axioms PlanarTiling.Distribution.productD_comm
#print axioms PlanarTiling.Distribution.productD_append
#print axioms PlanarTiling.Distribution.killed_factor
#print axioms PlanarTiling.Distribution.gen_factor
#print axioms PlanarTiling.Distribution.moment_step
-- PlanarTiling/HomotheticSeparation.lean
#print axioms PlanarTiling.Distribution.moments_separate
#print axioms PlanarTiling.Distribution.lemmaA1_homothetic
-- PlanarTiling/PencilRank.lean
#print axioms PlanarTiling.Pencil.factor
#print axioms PlanarTiling.Pencil.not_injective
#print axioms PlanarTiling.Pencil.range_drop
-- PlanarTiling/PencilLayer.lean
#print axioms PlanarTiling.Pencil.base_le
#print axioms PlanarTiling.Pencil.image_mem
#print axioms PlanarTiling.Pencil.extend_finite
#print axioms PlanarTiling.Pencil.Layer.drop
#print axioms PlanarTiling.Pencil.section_of_range
-- PlanarTiling/PencilStep.lean
#print axioms PlanarTiling.Pencil.mem_of_sub
#print axioms PlanarTiling.Pencil.Layer.advance
-- PlanarTiling/PencilClosure.lean
#print axioms PlanarTiling.Pencil.close_layers
#print axioms PlanarTiling.Pencil.finite_closure
#print axioms PlanarTiling.Pencil.Stable.addScale
-- PlanarTiling/FlatQuotient.lean
#print axioms PlanarTiling.Flat.zero_class
#print axioms PlanarTiling.Flat.Tiny.bounded
#print axioms PlanarTiling.Flat.preserve
#print axioms PlanarTiling.Flat.mult_class
#print axioms PlanarTiling.Flat.mult_commute
#print axioms PlanarTiling.Flat.Tiny.linear
#print axioms PlanarTiling.Flat.mult_linear
-- PlanarTiling/FlatSpectrum.lean
#print axioms PlanarTiling.Flat.cancel
#print axioms PlanarTiling.Flat.away
#print axioms PlanarTiling.Flat.no_eigen
#print axioms PlanarTiling.Flat.stable_zero
-- PlanarTiling/PencilRecords.lean
#print axioms PlanarTiling.Flat.Relation.scalar
#print axioms PlanarTiling.Flat.extend_form
#print axioms PlanarTiling.Flat.Relation.first
#print axioms PlanarTiling.Flat.Relation.second
-- PlanarTiling/RecordElimination.lean
#print axioms PlanarTiling.Flat.Relation.invariant
#print axioms PlanarTiling.Flat.Relation.dependent
#print axioms PlanarTiling.Flat.independent
-- PlanarTiling/SlopeControl.lean
#print axioms PlanarTiling.Flat.slope_bound
#print axioms PlanarTiling.Flat.slope_scale
#print axioms PlanarTiling.Flat.coord_tiny
-- PlanarTiling/SlopePencil.lean
#print axioms PlanarTiling.Flat.Detects.first
#print axioms PlanarTiling.Flat.Detects.nonreal
#print axioms PlanarTiling.Flat.times_inj
#print axioms PlanarTiling.Flat.times_sum
#print axioms PlanarTiling.Flat.times_scale
#print axioms PlanarTiling.Flat.shifted_eq
#print axioms PlanarTiling.Flat.make_relation
-- PlanarTiling/SlopeElimination.lean
#print axioms PlanarTiling.Flat.slope_elimination
#print axioms PlanarTiling.Flat.flat_form
-- PlanarTiling/SequenceBound.lean
#print axioms PlanarTiling.Flat.single
#print axioms PlanarTiling.Flat.null
#print axioms PlanarTiling.Flat.fixed
#print axioms PlanarTiling.Flat.Ctrl.add
#print axioms PlanarTiling.Flat.Ctrl.sub
#print axioms PlanarTiling.Flat.Ctrl.scale
#print axioms PlanarTiling.Flat.sumCtrl
#print axioms PlanarTiling.Flat.inductionCtrl
#print axioms PlanarTiling.Flat.Ctrl.trans
#print axioms PlanarTiling.Flat.Ctrl.map
#print axioms PlanarTiling.Flat.Ctrl.scalar
-- PlanarTiling/SequenceProduct.lean
#print axioms PlanarTiling.Flat.Ctrl.smul
#print axioms PlanarTiling.Flat.Ctrl.apply
#print axioms PlanarTiling.Flat.Ctrl.mul
#print axioms PlanarTiling.Flat.Ctrl.pow
#print axioms PlanarTiling.Flat.Ctrl.range
-- PlanarTiling/ControlTests.lean
#print axioms PlanarTiling.Flat.ctrl_finite
#print axioms PlanarTiling.Flat.ctrl_test
#print axioms PlanarTiling.Flat.ctrl_from_bounded
#print axioms PlanarTiling.Flat.eval_onto
#print axioms PlanarTiling.Flat.ctrl_dual
-- PlanarTiling/AllOrders.lean
#print axioms PlanarTiling.Flat.Scale.bdd
#print axioms PlanarTiling.Flat.Scale.powers
#print axioms PlanarTiling.Flat.Scale.weaken
#print axioms PlanarTiling.Flat.Ctrl.bdd
#print axioms PlanarTiling.Flat.FlatAt.scalar
#print axioms PlanarTiling.Flat.flat_test
#print axioms PlanarTiling.Flat.FlatAt.map
#print axioms PlanarTiling.Flat.FlatAt.pow
#print axioms PlanarTiling.Flat.FlatAt.of_pow
#print axioms PlanarTiling.Flat.ctrl_eliminate
-- PlanarTiling/TruncatedExponential.lean
#print axioms PlanarTiling.Flat.part_zero
#print axioms PlanarTiling.Flat.part_step
#print axioms PlanarTiling.Flat.term_diff
#print axioms PlanarTiling.Flat.part_diff
#print axioms PlanarTiling.Flat.ctrl_form
#print axioms PlanarTiling.Flat.Ctrl.term_bound
#print axioms PlanarTiling.Flat.Ctrl.part_bound
#print axioms PlanarTiling.Flat.Ctrl.part_small
-- PlanarTiling/CancelJet.lean
#print axioms PlanarTiling.Flat.form_sub
#print axioms PlanarTiling.Flat.shift_identity
#print axioms PlanarTiling.Flat.Ctrl.constMul
#print axioms PlanarTiling.Flat.Ctrl.mulBound
#print axioms PlanarTiling.Flat.Ctrl.boundMul
#print axioms PlanarTiling.Flat.revise_bounded
#print axioms PlanarTiling.Flat.Cancels.revise_at
-- PlanarTiling/RecoverSlot.lean
#print axioms PlanarTiling.Flat.Cancels.recover
#print axioms PlanarTiling.Flat.revise_at_self
#print axioms PlanarTiling.Flat.commutator_drop
-- PlanarTiling/ComparableSeparation.lean
#print axioms PlanarTiling.Flat.comparable
-- PlanarTiling/DominantCoordinate.lean
#print axioms PlanarTiling.Flat.total_order
#print axioms PlanarTiling.Flat.finite_winner
#print axioms PlanarTiling.Flat.maximal_scalar
#print axioms PlanarTiling.Flat.dominant_scalar
-- PlanarTiling/RescaleCoefficients.lean
#print axioms PlanarTiling.Flat.inv_bound
#print axioms PlanarTiling.Flat.Ctrl.normalize
#print axioms PlanarTiling.Flat.inv_error
#print axioms PlanarTiling.Flat.zero_if_normalized
#print axioms PlanarTiling.Flat.uniform_control
-- PlanarTiling/ClusterScale.lean
#print axioms PlanarTiling.Flat.close_zero
#print axioms PlanarTiling.Flat.Close.of_le
#print axioms PlanarTiling.Flat.Close.swap
#print axioms PlanarTiling.Flat.Close.add
#print axioms PlanarTiling.Flat.Close.chain
#print axioms PlanarTiling.Flat.remote
#print axioms PlanarTiling.Flat.Positions.restrict
#print axioms PlanarTiling.Flat.Positions.diff
#print axioms PlanarTiling.Flat.Positions.length
-- PlanarTiling/NearestPair.lean
#print axioms PlanarTiling.Flat.Positions.closest
#print axioms PlanarTiling.Flat.Spacing.cluster
#print axioms PlanarTiling.Flat.Positions.cover
#print axioms PlanarTiling.Flat.Spacing.apart
-- PlanarTiling/ScalePartition.lean
#print axioms PlanarTiling.Flat.clustering
#print axioms PlanarTiling.Flat.fiber_subset
#print axioms PlanarTiling.Flat.Clustering.same
#print axioms PlanarTiling.Flat.Clustering.fewer
#print axioms PlanarTiling.Flat.Clustering.smaller
#print axioms PlanarTiling.Flat.Clustering.many
#print axioms PlanarTiling.Flat.Clustering.transverse
-- PlanarTiling/DistributionModel.lean
#print axioms PlanarTiling.Distribution.Model.power
#print axioms PlanarTiling.Distribution.Model.jet_eq
#print axioms PlanarTiling.Distribution.Model.components
#print axioms PlanarTiling.Distribution.Model.op_bound
#print axioms PlanarTiling.Distribution.Model.power_bound
#print axioms PlanarTiling.Distribution.Model.jet_bound
-- PlanarTiling/MovingPairing.lean
#print axioms PlanarTiling.Distribution.family_bound
#print axioms PlanarTiling.Distribution.Model.observe_zero
#print axioms PlanarTiling.Distribution.Model.observe_bound
#print axioms PlanarTiling.Distribution.Model.observe_taylor
-- PlanarTiling/SeparatingTests.lean
#print axioms PlanarTiling.Distribution.record_vector
#print axioms PlanarTiling.Distribution.flat_by_separation
#print axioms PlanarTiling.Distribution.Compatible.jet
-- PlanarTiling/FlatSignals.lean
#print axioms PlanarTiling.Distribution.SignalBound.weaken
#print axioms PlanarTiling.Distribution.SignalBound.subtract
#print axioms PlanarTiling.Distribution.SignalBound.divide
#print axioms PlanarTiling.Distribution.SignalBound.jet
-- PlanarTiling/SingleCluster.lean
#print axioms PlanarTiling.Distribution.Probes.comparable_case
#print axioms PlanarTiling.Distribution.choose_scale
#print axioms PlanarTiling.Distribution.Probes.single_cluster
#print axioms PlanarTiling.Distribution.Separates.with_error
-- PlanarTiling/ClusterTaylor.lean
#print axioms PlanarTiling.Distribution.approximate_one
#print axioms PlanarTiling.Distribution.collapse_ctrl
#print axioms PlanarTiling.Distribution.collapse_error
#print axioms PlanarTiling.Distribution.collapse_bound
-- PlanarTiling/ArbitraryScales.lean
#print axioms PlanarTiling.Distribution.fiber_vanishes
#print axioms PlanarTiling.Distribution.Probes.separation
-- PlanarTiling/ModelSeparation.lean
#print axioms PlanarTiling.Distribution.exists_spacing
#print axioms PlanarTiling.Distribution.flat_constant
#print axioms PlanarTiling.Distribution.local_vanishes
#print axioms PlanarTiling.Distribution.Probes.zero
-- PlanarTiling/CoordinateRing.lean
#print axioms PlanarTiling.Coordinates.evalAt_first
#print axioms PlanarTiling.Coordinates.evalAt_second
#print axioms PlanarTiling.Coordinates.dx_first
#print axioms PlanarTiling.Coordinates.dy_eq
#print axioms PlanarTiling.Coordinates.dy_first
#print axioms PlanarTiling.Coordinates.nonconstant
#print axioms PlanarTiling.Coordinates.nonzero_coeff
-- PlanarTiling/DescentDegree.lean
#print axioms PlanarTiling.Coordinates.minimal_degree
#print axioms PlanarTiling.Coordinates.degree_drop
#print axioms PlanarTiling.Coordinates.minimal_derivative
-- PlanarTiling/TangentDerivation.lean
#print axioms PlanarTiling.Coordinates.tangent_eq
#print axioms PlanarTiling.Coordinates.tangent_self
#print axioms PlanarTiling.Coordinates.tangent_first
#print axioms PlanarTiling.Coordinates.stable
#print axioms PlanarTiling.Coordinates.first_derivation
-- PlanarTiling/RealDirections.lean
#print axioms PlanarTiling.Coordinates.onto_of_pair
#print axioms PlanarTiling.Coordinates.direction_onto
#print axioms PlanarTiling.Coordinates.detects
-- PlanarTiling/ProjectSubmodule.lean
#print axioms PlanarTiling.ScalarAction.descent_eq
#print axioms PlanarTiling.ScalarAction.visible_larger
-- PlanarTiling/SeparatingCoordinates.lean
#print axioms PlanarTiling.ScalarAction.visible_start
#print axioms PlanarTiling.ScalarAction.visible_mul
#print axioms PlanarTiling.ScalarAction.separate
-- PlanarTiling/MaximalKernel.lean
#print axioms PlanarTiling.ScalarAction.choose_best
#print axioms PlanarTiling.ScalarAction.Best.cancel
#print axioms PlanarTiling.ScalarAction.Best.mult
#print axioms PlanarTiling.ScalarAction.Best.inactive
#print axioms PlanarTiling.ScalarAction.Best.pure
#print axioms PlanarTiling.ScalarAction.Best.survives
-- PlanarTiling/FaithfulDomain.lean
#print axioms PlanarTiling.ScalarAction.Active.avoids
#print axioms PlanarTiling.ScalarAction.Pure.prime
#print axioms PlanarTiling.ScalarAction.Pure.reflects
#print axioms PlanarTiling.ScalarAction.Pure.coordinate
-- PlanarTiling/DifferentialAction.lean
#print axioms PlanarTiling.Distribution.commute_second
#print axioms PlanarTiling.Distribution.action_first
#print axioms PlanarTiling.Distribution.action_second
#print axioms PlanarTiling.Distribution.action_apply
#print axioms PlanarTiling.Distribution.action_const
#print axioms PlanarTiling.Distribution.action_tower
#print axioms PlanarTiling.Distribution.action_form
#print axioms PlanarTiling.Distribution.coordinate_induction
-- PlanarTiling/PolynomialIdentity.lean
#print axioms PlanarTiling.Distribution.first_smul
#print axioms PlanarTiling.Distribution.second_smul
#print axioms PlanarTiling.Distribution.LocalZero.scale
#print axioms PlanarTiling.Distribution.LocalZero.add
#print axioms PlanarTiling.Distribution.LocalZero.genOp
#print axioms PlanarTiling.Distribution.LocalZero.polynomial
#print axioms PlanarTiling.Distribution.regular_zero
#print axioms PlanarTiling.Distribution.Regular.polynomial
-- PlanarTiling/AdmissibleSymbols.lean
#print axioms PlanarTiling.Distribution.symbols_append
#print axioms PlanarTiling.Distribution.symbol_mem
#print axioms PlanarTiling.Distribution.symbol_smul
#print axioms PlanarTiling.Distribution.symbols_smul
#print axioms PlanarTiling.Distribution.symbol_detect
-- PlanarTiling/CoordinateModel.lean
#print axioms PlanarTiling.Distribution.quotient_directions
#print axioms PlanarTiling.Distribution.quotient_compatible
#print axioms PlanarTiling.Distribution.pure_zero
-- PlanarTiling/GeneratedDistributions.lean
#print axioms PlanarTiling.Distribution.generated_noetherian
#print axioms PlanarTiling.Distribution.generated_regular
#print axioms PlanarTiling.Distribution.generated_killed
#print axioms PlanarTiling.Distribution.active_if_unseparated
#print axioms PlanarTiling.Distribution.active_nonzero
-- PlanarTiling/GeneralSeparation.lean
#print axioms PlanarTiling.Distribution.image_vanishes
#print axioms PlanarTiling.Distribution.best_zero
#print axioms PlanarTiling.Distribution.image_zero
#print axioms PlanarTiling.Distribution.lemmaA1
-- PlanarTiling/SeparationPolynomial.lean
#print axioms PlanarTiling.Distribution.symbol_nonzero
#print axioms PlanarTiling.Distribution.symbols_nonzero
#print axioms PlanarTiling.Distribution.lemmaA1_polynomial
-- PlanarTiling/MatchingBijection.lean
#print axioms PlanarTiling.Construction.second_read
#print axioms PlanarTiling.Construction.possible_fiber
#print axioms PlanarTiling.Construction.possible_unique
#print axioms PlanarTiling.Construction.lemma61
-- PlanarTiling/VerticalSplitting.lean
#print axioms PlanarTiling.Project.lemma81_splitting
-- PlanarTiling.lean
#print axioms PlanarTiling.reduction_iff
#print axioms PlanarTiling.decomposition_iff
#print axioms PlanarTiling.tile_of_lemma51
#print axioms PlanarTiling.star_tiles
#print axioms PlanarTiling.star_witness
#print axioms PlanarTiling.main_of_reductions
#print axioms PlanarTiling.main_of_borel_stable
#print axioms PlanarTiling.main_of_projection_period
#print axioms PlanarTiling.decomposition
#print axioms PlanarTiling.manuscript_results
-- PlanarTiling/CompactColumns.lean
#print axioms PlanarTiling.CompactMasks.cardCol
#print axioms PlanarTiling.CompactMasks.col_data
#print axioms PlanarTiling.CompactMasks.Col.le
#print axioms PlanarTiling.CompactMasks.heightSum
#print axioms PlanarTiling.CompactMasks.column_heights
#print axioms PlanarTiling.CompactMasks.rect_exists
#print axioms PlanarTiling.CompactMasks.rect_unique
-- PlanarTiling/CompactWindow.lean
#print axioms PlanarTiling.CompactMasks.make_window
#print axioms PlanarTiling.CompactMasks.Window.wide_enough
#print axioms PlanarTiling.CompactMasks.Window.tile_bound
#print axioms PlanarTiling.CompactMasks.Window.covering_window
#print axioms PlanarTiling.CompactMasks.Window.exactly_one
#print axioms PlanarTiling.CompactMasks.Window.sum_hits
#print axioms PlanarTiling.CompactMasks.Window.v_bounds
#print axioms PlanarTiling.CompactMasks.Window.v_two
#print axioms PlanarTiling.CompactMasks.Window.vertical_count
#print axioms PlanarTiling.CompactMasks.Window.vertical_total
-- PlanarTiling/CompactCounts.lean
#print axioms PlanarTiling.CompactMasks.sum_lanes
#print axioms PlanarTiling.CompactMasks.lane_bounds
#print axioms PlanarTiling.CompactMasks.Window.strip_bounds
#print axioms PlanarTiling.CompactMasks.Window.one_height
#print axioms PlanarTiling.CompactMasks.Window.sum_height
#print axioms PlanarTiling.CompactMasks.Window.vertical_integer
#print axioms PlanarTiling.CompactMasks.Window.both_short
#print axioms PlanarTiling.CompactMasks.Window.total_eq
#print axioms PlanarTiling.CompactMasks.Window.level_eq
#print axioms PlanarTiling.CompactMasks.Window.constant_count
#print axioms PlanarTiling.CompactMasks.Window.lane_lengths
#print axioms PlanarTiling.CompactMasks.Window.area_identity
#print axioms PlanarTiling.CompactMasks.Window.horizontal_rat
#print axioms PlanarTiling.CompactMasks.Window.exists_label
-- PlanarTiling/CompactOrbit.lean
#print axioms PlanarTiling.CompactMasks.arc_restrict
#print axioms PlanarTiling.CompactMasks.mask_columns
#print axioms PlanarTiling.CompactMasks.Window.arc_balance
#print axioms PlanarTiling.CompactMasks.Window.same_cut
#print axioms PlanarTiling.CompactMasks.Window.read_mask
#print axioms PlanarTiling.CompactMasks.Window.sample_eq
#print axioms PlanarTiling.CompactMasks.Window.portions
#print axioms PlanarTiling.CompactMasks.Window.portion_eq
#print axioms PlanarTiling.CompactMasks.Window.spliced
#print axioms PlanarTiling.CompactMasks.Window.portion_swap
#print axioms PlanarTiling.CompactMasks.Window.full_inside
#print axioms PlanarTiling.CompactMasks.Window.full_count
#print axioms PlanarTiling.CompactMasks.Window.on_orbit
-- PlanarTiling/CompactEndpoints.lean
#print axioms PlanarTiling.CompactMasks.counts_of_cover
#print axioms PlanarTiling.CompactMasks.proposition31
#print axioms PlanarTiling.CompactMasks.rational_vertical
#print axioms PlanarTiling.CompactMasks.no_flc_of_corners
#print axioms PlanarTiling.CompactMasks.witness_of_cover_and_corners
-- PlanarTiling/CompactCorners.lean
#print axioms PlanarTiling.CompactMasks.rect_sizes
#print axioms PlanarTiling.CompactMasks.rect_partition
#print axioms PlanarTiling.CompactMasks.paper_corners
#print axioms PlanarTiling.CompactMasks.four_eval
#print axioms PlanarTiling.CompactMasks.projected_balance
#print axioms PlanarTiling.CompactMasks.separated_corners
#print axioms PlanarTiling.CompactMasks.pair_period
#print axioms PlanarTiling.CompactMasks.test_four
#print axioms PlanarTiling.CompactMasks.test_corners
-- PlanarTiling/CompactMoment.lean
#print axioms PlanarTiling.CompactMasks.byColumn
#print axioms PlanarTiling.CompactMasks.onCol_def
#print axioms PlanarTiling.CompactMasks.second_col
#print axioms PlanarTiling.CompactMasks.second_sum
#print axioms PlanarTiling.CompactMasks.square_moment
#print axioms PlanarTiling.CompactMasks.shift_nonneg
#print axioms PlanarTiling.CompactMasks.zero_faces
#print axioms PlanarTiling.CompactMasks.above_zero
-- PlanarTiling/CompactVertical.lean
#print axioms PlanarTiling.CompactMasks.cut_moment
#print axioms PlanarTiling.CompactMasks.vertical_return
-- PlanarTiling/CompactLabels.lean
#print axioms PlanarTiling.CompactMasks.scale_cut
#print axioms PlanarTiling.CompactMasks.beta_ne_zero_label
#print axioms PlanarTiling.CompactMasks.height_label
#print axioms PlanarTiling.CompactMasks.edge_axis_label
#print axioms PlanarTiling.CompactMasks.cut_col
#print axioms PlanarTiling.CompactMasks.cut_restriction
-- PlanarTiling/CompactExtreme.lean
#print axioms PlanarTiling.CompactMasks.before_last
#print axioms PlanarTiling.CompactMasks.misses_target
#print axioms PlanarTiling.CompactMasks.ReadLabel.natural
#print axioms PlanarTiling.CompactMasks.ReadLabel.discard
#print axioms PlanarTiling.CompactMasks.ReadLabel.last
-- PlanarTiling/CompactNoFull.lean
#print axioms PlanarTiling.CompactMasks.force_pair_period
#print axioms PlanarTiling.CompactMasks.gap_period
#print axioms PlanarTiling.CompactMasks.forbidden_gap
#print axioms PlanarTiling.CompactMasks.no_full
#print axioms PlanarTiling.CompactMasks.proposition32
#print axioms PlanarTiling.CompactMasks.corollary33
-- PlanarTiling/TableInterface.lean
-- PlanarTiling/LiftTableVertical.lean
#print axioms PlanarTiling.LiftTable.split_column
#print axioms PlanarTiling.LiftTable.special_residues
#print axioms PlanarTiling.LiftTable.final_column
#print axioms PlanarTiling.LiftTable.other_column
#print axioms PlanarTiling.LiftTable.index_iff
#print axioms PlanarTiling.LiftTable.base_bounds
#print axioms PlanarTiling.LiftTable.recover_digit
#print axioms PlanarTiling.LiftTable.index_data
#print axioms PlanarTiling.LiftTable.shear_ordinary
#print axioms PlanarTiling.LiftTable.shear_final
#print axioms PlanarTiling.LiftTable.cell_mod
#print axioms PlanarTiling.LiftTable.unique_vertical
#print axioms PlanarTiling.LiftTable.vertical_residues
-- PlanarTiling/LiftTableHorizontal.lean
#print axioms PlanarTiling.LiftTable.allowed_congr
#print axioms PlanarTiling.LiftTable.allowed_base
#print axioms PlanarTiling.LiftTable.base_lift
#print axioms PlanarTiling.LiftTable.index_mod
#print axioms PlanarTiling.LiftTable.first_only
#print axioms PlanarTiling.LiftTable.digit_unique
#print axioms PlanarTiling.LiftTable.first_exists
#print axioms PlanarTiling.LiftTable.second_exists
#print axioms PlanarTiling.LiftTable.route_index
#print axioms PlanarTiling.LiftTable.horizontal
-- PlanarTiling/LiftTableCover.lean
#print axioms PlanarTiling.LiftTable.centers_countable
#print axioms PlanarTiling.LiftTable.align
#print axioms PlanarTiling.LiftTable.active_iff
#print axioms PlanarTiling.LiftTable.mem_tile
#print axioms PlanarTiling.LiftTable.hit
#print axioms PlanarTiling.LiftTable.pointwise
#print axioms PlanarTiling.LiftTable.covers
#print axioms PlanarTiling.LiftTable.exists_cover
-- PlanarTiling/TableColumns.lean
#print axioms PlanarTiling.Table.mask_mem
#print axioms PlanarTiling.Table.mask_lift
-- PlanarTiling/FinitePartitions.lean
#print axioms PlanarTiling.Table.FiniteModel.digit_val
#print axioms PlanarTiling.Table.FiniteModel.residue_val
#print axioms PlanarTiling.Table.FiniteModel.point_surj
#print axioms PlanarTiling.Table.FiniteModel.project_allowed
#print axioms PlanarTiling.Table.FiniteModel.mask_point
-- PlanarTiling/FiniteRows.lean
#print axioms PlanarTiling.Table.FiniteModel.triple_mem
#print axioms PlanarTiling.Table.FiniteModel.triple_diff
#print axioms PlanarTiling.Table.FiniteModel.represents_iff
#print axioms PlanarTiling.Table.FiniteModel.finite_partitions
-- PlanarTiling/TableCells.lean
#print axioms PlanarTiling.Table.Cell.good_iff
#print axioms PlanarTiling.Table.Cell.signed_spec
#print axioms PlanarTiling.Table.Cell.signed_inv
#print axioms PlanarTiling.Table.Cell.decode
#print axioms PlanarTiling.Table.Cell.encode
-- PlanarTiling/TableDigits.lean
#print axioms PlanarTiling.Table.I_bound
#print axioms PlanarTiling.Table.J_bound
#print axioms PlanarTiling.Table.Y_bound
#print axioms PlanarTiling.Table.R_bound
#print axioms PlanarTiling.Table.F_bound
#print axioms PlanarTiling.Table.I_decomp
#print axioms PlanarTiling.Table.J_decomp
#print axioms PlanarTiling.Table.Y_decomp
#print axioms PlanarTiling.Table.R_eq
#print axioms PlanarTiling.Table.R_zero
#print axioms PlanarTiling.Table.not0
#print axioms PlanarTiling.Table.not1
#print axioms PlanarTiling.Table.pack
#print axioms PlanarTiling.Table.join_mod
#print axioms PlanarTiling.Table.crt
#print axioms PlanarTiling.Table.entry_congr
-- PlanarTiling/TableZero.lean
#print axioms PlanarTiling.Table.eps_F
#print axioms PlanarTiling.Table.digit_spec
#print axioms PlanarTiling.Table.zero_l
#print axioms PlanarTiling.Table.low₀
#print axioms PlanarTiling.Table.hit₀_read
#print axioms PlanarTiling.Table.sub_cancel
#print axioms PlanarTiling.Table.hit₀_unique
#print axioms PlanarTiling.Table.take3
#print axioms PlanarTiling.Table.take5
#print axioms PlanarTiling.Table.take7
#print axioms PlanarTiling.Table.hit₀_exists
-- PlanarTiling/TableOne.lean
#print axioms PlanarTiling.Table.side_bound
#print axioms PlanarTiling.Table.hit₁_aux3
#print axioms PlanarTiling.Table.hit₁_aux5
#print axioms PlanarTiling.Table.read₁
#print axioms PlanarTiling.Table.hit₁_read
#print axioms PlanarTiling.Table.F_eq
#print axioms PlanarTiling.Table.hit₁_unique
#print axioms PlanarTiling.Table.valid₁
#print axioms PlanarTiling.Table.place_y
#print axioms PlanarTiling.Table.hit₁_exists
-- PlanarTiling/TableLemma.lean
#print axioms PlanarTiling.Table.hit_false
#print axioms PlanarTiling.Table.hit_true
#print axioms PlanarTiling.Table.hit_of_select
#print axioms PlanarTiling.Table.hit_exists
#print axioms PlanarTiling.Table.hit_same
#print axioms PlanarTiling.Table.hit_unique
#print axioms PlanarTiling.Table.select_off
#print axioms PlanarTiling.Table.select_same
#print axioms PlanarTiling.Table.select_unique
#print axioms PlanarTiling.Table.lemma21
-- PlanarTiling/GeneralFixedRegion.lean
#print axioms PlanarTiling.Average.General.Board.site_iff
#print axioms PlanarTiling.Average.General.Board.row_iff
#print axioms PlanarTiling.Average.General.Board.support_move
#print axioms PlanarTiling.Average.General.Board.support_delta
#print axioms PlanarTiling.Average.General.Board.support_piece
#print axioms PlanarTiling.Average.General.Board.restrict_sites
#print axioms PlanarTiling.Average.General.Board.conv_sites
#print axioms PlanarTiling.Average.General.Board.row_sites
#print axioms PlanarTiling.Average.General.Board.meets_of_eq
#print axioms PlanarTiling.Average.General.Board.Meets.project
#print axioms PlanarTiling.Average.General.Board.row_from_int
#print axioms PlanarTiling.Average.General.Board.RowStable.period
#print axioms PlanarTiling.Average.General.Board.RowStable.nsmul
#print axioms PlanarTiling.Average.General.drop_sum
#print axioms PlanarTiling.Average.General.Board.RowStable.lower
#print axioms PlanarTiling.Average.General.Board.lamp_bounded
#print axioms PlanarTiling.Average.General.Board.conv_piece
#print axioms PlanarTiling.Average.General.Pattern.bdd
#print axioms PlanarTiling.Average.General.Pattern.h_bdd
#print axioms PlanarTiling.Average.General.Pattern.h_range
#print axioms PlanarTiling.Average.General.Pattern.h_period
#print axioms PlanarTiling.Average.General.Pattern.h_support
#print axioms PlanarTiling.Average.General.Pattern.meets
#print axioms PlanarTiling.Average.General.Pattern.step_ne
#print axioms PlanarTiling.Average.General.Pattern.aligned_allowed
#print axioms PlanarTiling.Average.General.Pattern.higher
#print axioms PlanarTiling.Average.General.Pattern.polynomial
#print axioms PlanarTiling.Average.General.Pattern.row_period
#print axioms PlanarTiling.Average.General.Board.index
#print axioms PlanarTiling.Average.General.Board.pairs
#print axioms PlanarTiling.Average.General.Filling.values
#print axioms PlanarTiling.Average.General.Filling.project_identity
#print axioms PlanarTiling.Average.General.Filling.projection_bound
#print axioms PlanarTiling.Average.General.Filling.extreme
#print axioms PlanarTiling.Average.General.Filling.match_limit
#print axioms PlanarTiling.Average.General.agree_exists
#print axioms PlanarTiling.Average.General.Agrees.sum
#print axioms PlanarTiling.Average.General.Agrees.support_subset
#print axioms PlanarTiling.Average.General.Agrees.pass
#print axioms PlanarTiling.Average.General.Agrees.periodic
#print axioms PlanarTiling.Average.General.Agrees.meets
#print axioms PlanarTiling.Average.General.Agrees.rows
#print axioms PlanarTiling.Average.General.Filling.limit
#print axioms PlanarTiling.Average.General.Follows.limit
#print axioms PlanarTiling.Average.General.Filling.next
#print axioms PlanarTiling.Average.General.Filling.process
#print axioms PlanarTiling.Average.General.Follows.line
#print axioms PlanarTiling.Average.General.Filling.unique
#print axioms PlanarTiling.Average.General.Filling.bit_sample
#print axioms PlanarTiling.Average.General.pick_across
#print axioms PlanarTiling.Average.General.pick_along
#print axioms PlanarTiling.Average.General.Board.RowStable.pick_eq
#print axioms PlanarTiling.Average.General.pick_supported
#print axioms PlanarTiling.Average.General.Filling.filled_binary
#print axioms PlanarTiling.Average.General.Filling.filled_sites
#print axioms PlanarTiling.Average.General.Filling.filled_sum
#print axioms PlanarTiling.Average.General.Filling.filled_period
#print axioms PlanarTiling.Average.General.Board.transverse
#print axioms PlanarTiling.Average.General.Filling.period_multiple
#print axioms PlanarTiling.Average.General.Filling.to_binary
#print axioms PlanarTiling.Average.General.exact_board
#print axioms PlanarTiling.Average.General.unit_det
#print axioms PlanarTiling.Average.General.east_mem
#print axioms PlanarTiling.Average.General.north_mem
#print axioms PlanarTiling.Average.General.grid_iff
#print axioms PlanarTiling.Average.General.grid_span
#print axioms PlanarTiling.Average.General.grid_shared
#print axioms PlanarTiling.Average.General.clear_one
#print axioms PlanarTiling.Average.General.projection
#print axioms PlanarTiling.Average.General.Projection.uniform
#print axioms PlanarTiling.Average.General.IsPoly.derive
#print axioms PlanarTiling.Average.General.IsPoly.up
#print axioms PlanarTiling.Average.General.IsPoly.add
#print axioms PlanarTiling.Average.General.IsPoly.times
#print axioms PlanarTiling.Average.General.IsPoly.scale
#print axioms PlanarTiling.Average.General.power_poly
#print axioms PlanarTiling.Average.General.power_dense
#print axioms PlanarTiling.Average.General.Directions.dg
#print axioms PlanarTiling.Average.General.Directions.permit
#print axioms PlanarTiling.Average.General.Directions.scale
#print axioms PlanarTiling.Average.General.Directions.good_mul
#print axioms PlanarTiling.Average.General.Directions.good_lin
#print axioms PlanarTiling.Average.General.Directions.enlarge
#print axioms PlanarTiling.Average.General.Directions.universal
#print axioms PlanarTiling.Average.General.pull_support
#print axioms PlanarTiling.Average.General.offset_add
#print axioms PlanarTiling.Average.General.offset_area
#print axioms PlanarTiling.Average.General.row_periodic
#print axioms PlanarTiling.Average.General.Scheme.good_offset
#print axioms PlanarTiling.Average.General.Scheme.row_eq
#print axioms PlanarTiling.Average.General.Scheme.sum_eq
#print axioms PlanarTiling.Average.General.Scheme.meets
#print axioms PlanarTiling.Average.General.Scheme.repull
#print axioms PlanarTiling.Average.General.Scheme.phase_sample
#print axioms PlanarTiling.Average.General.Scheme.high_eq
#print axioms PlanarTiling.Average.General.lim_equal
#print axioms PlanarTiling.Average.General.lim_site
#print axioms PlanarTiling.Average.General.limit_draft
#print axioms PlanarTiling.Average.General.near_zero
#print axioms PlanarTiling.Average.General.degree_top
#print axioms PlanarTiling.Average.General.Draft.improve
#print axioms PlanarTiling.Average.General.Draft.many
#print axioms PlanarTiling.Average.General.Draft.uniform
#print axioms PlanarTiling.Average.General.Draft.slower
#print axioms PlanarTiling.Average.General.Draft.lower
#print axioms PlanarTiling.Average.General.Draft.finish
#print axioms PlanarTiling.Average.General.Draft.solve
#print axioms PlanarTiling.Average.General.Pattern.finish
#print axioms PlanarTiling.Average.General.Board.periodize
#print axioms PlanarTiling.Average.General.target_rep
#print axioms PlanarTiling.Average.General.fixedRegion
-- PlanarTiling/GeneralPaper.lean
#print axioms PlanarTiling.Paper.cosets_period
#print axioms PlanarTiling.Paper.cosets_locfinite
#print axioms PlanarTiling.Paper.product_on_cosets
#print axioms PlanarTiling.Paper.lemma71
-- PlanarTiling/LiftTablePeriods.lean
#print axioms PlanarTiling.LiftTable.centers_union
#print axioms PlanarTiling.LiftTable.active_exclusion
#print axioms PlanarTiling.LiftTable.disjoint
#print axioms PlanarTiling.LiftTable.nonempty
#print axioms PlanarTiling.LiftTable.active_translate
#print axioms PlanarTiling.LiftTable.center_translate
#print axioms PlanarTiling.LiftTable.grid_period
#print axioms PlanarTiling.LiftTable.independent
#print axioms PlanarTiling.LiftTable.periodic_parts
#print axioms PlanarTiling.LiftTable.common
#print axioms PlanarTiling.LiftTable.step_height
#print axioms PlanarTiling.LiftTable.grid_inter
#print axioms PlanarTiling.LiftTable.grid_ne
-- PlanarTiling/LiftTablePresentation.lean
#print axioms PlanarTiling.LiftTable.decode_active
#print axioms PlanarTiling.LiftTable.center_unique
#print axioms PlanarTiling.LiftTable.injective
#print axioms PlanarTiling.LiftTable.decode_branch
#print axioms PlanarTiling.LiftTable.range_eq
#print axioms PlanarTiling.LiftTable.finite_union
#print axioms PlanarTiling.LiftTable.presentation
#print axioms PlanarTiling.LiftTable.two_lattices
-- PlanarTiling/PaperWitness.lean
#print axioms PlanarTiling.Paper.lemma21
#print axioms PlanarTiling.Paper.pointwise420
#print axioms PlanarTiling.Paper.cover420
#print axioms PlanarTiling.Paper.tile420
#print axioms PlanarTiling.Paper.two_lattices420
#print axioms PlanarTiling.Paper.witness420

-- PlanarTiling/Paper420.lean
#print axioms PlanarTiling.Paper420.example420
#print axioms PlanarTiling.Paper420.many_classes420
#print axioms PlanarTiling.Paper420.min_classes420
