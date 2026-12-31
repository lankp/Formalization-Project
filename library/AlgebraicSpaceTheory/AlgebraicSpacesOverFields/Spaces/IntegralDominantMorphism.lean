/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IntegralDominantMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralSpace
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.CodimensionZeroCriterion
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Different.Support.EtaleDiscreteFibres
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.EtaleChartGeneralizations
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresFiniteDecent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreConditions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericPointsFiniteComponents
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.DimensionFormula
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.DimensionSemicontinuity
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Proper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RationalMaps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Groupoids.More.FinitePart.Smallness
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RationalFunctions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.Topology.Dimension.DimensionFunction
public import SchemeTheory.ConstructionsOfSchemes.RelativeDifferentialStalk.PullbackMono
public import SchemeTheory.Descent.Germ.TranscendenceDegreeFinite
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.ResidueFieldDegree
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale

/-!
# The dimension formula for dominant morphisms of integral algebraic spaces

Let `f : X ⟶ Y` be a dominant morphism locally of finite type of integral algebraic spaces with `Y`
locally Noetherian, and let `r` be the transcendence degree of `f` at the generic point of `X`.

## Main results

* `AlgebraicGeometry.Space.dimension_le_dimension_add_transcendenceDegree`: `dim X ≤ dim Y + r`
* `AlgebraicGeometry.Space.dimension_eq_dimension_add_transcendenceDegree`: equality for `f` proper

## References

* [Stacks Project, Tag 0EDC](https://stacks.math.columbia.edu/tag/0EDC)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-! ### Chains of specializations and the Krull dimension -/

section Chains

open TopologicalSpace

/-- A `T₀` space with points `z 0, …, z n` such that each `z (i + 1)` is a generalization of `z i`
other than `z i` has Krull dimension at least `n`. -/
private theorem natCast_le_topologicalKrullDim_of_chain {α : Type*} [TopologicalSpace α]
    [T0Space α] (n : ℕ) (z : ℕ → α) (hstep : ∀ i < n, z (i + 1) ⤳ z i)
    (hne : ∀ i < n, z (i + 1) ≠ z i) :
    (n : WithBot ℕ∞) ≤ topologicalKrullDim α := by
  have hlt : ∀ i < n,
      (⟨closure {z i}, isIrreducible_singleton.closure, isClosed_closure⟩ :
          IrreducibleCloseds α) <
        ⟨closure {z (i + 1)}, isIrreducible_singleton.closure, isClosed_closure⟩ := by
    intro i hi
    have hs : z (i + 1) ⤳ z i := hstep i hi
    refine lt_of_le_of_ne
      (SetLike.coe_subset_coe.mp (specializes_iff_closure_subset.mp hs)) fun heq ↦ ?_
    have heq' : closure ({z i} : Set α) = closure {z (i + 1)} :=
      congrArg (fun t : IrreducibleCloseds α ↦ (t : Set α)) heq
    exact hne i hi (hs.antisymm (specializes_iff_closure_subset.mpr heq'.symm.subset)).eq
  rw [topologicalKrullDim]
  exact Order.le_krullDim_iff.mpr ⟨LTSeries.mk n
    (fun i ↦ ⟨closure {z (i : ℕ)}, isIrreducible_singleton.closure, isClosed_closure⟩)
    (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by simpa using hlt i.1 i.2), by simp⟩

/-- A quasi-sober space of Krull dimension at least `n` has points `z 0, …, z n` such that each
`z (i + 1)` is a generalization of `z i` other than `z i`. -/
private theorem exists_specializes_chain_of_natCast_le_topologicalKrullDim (α : Type*)
    [TopologicalSpace α] [QuasiSober α] (n : ℕ)
    (hn : (n : WithBot ℕ∞) ≤ topologicalKrullDim α) :
    ∃ z : ℕ → α, (∀ i < n, z (i + 1) ⤳ z i) ∧ (∀ i < n, z (i + 1) ≠ z i) := by
  rw [topologicalKrullDim] at hn
  obtain ⟨l, hl⟩ := Order.le_krullDim_iff.mp hn
  classical
  set D : ℕ → IrreducibleCloseds α := fun i ↦ l.toFun ⟨min i l.length, by lia⟩
  have hDlt : ∀ i < n, D i < D (i + 1) := by
    intro i hi
    refine l.strictMono ?_
    simp only [Fin.mk_lt_mk]
    lia
  have hclos : ∀ i, closure ({(D i).isIrreducible.genericPoint} : Set α) = (D i : Set α) :=
    fun i ↦ (D i).isIrreducible.closure_genericPoint (D i).isClosed
  refine ⟨fun i ↦ (D i).isIrreducible.genericPoint, ?_, ?_⟩
  · intro i hi
    refine specializes_iff_closure_subset.mpr ?_
    rw [hclos i, hclos (i + 1)]
    exact SetLike.coe_subset_coe.mpr (hDlt i hi).le
  · intro i hi heq
    refine (hDlt i hi).ne (IrreducibleCloseds.ext ?_)
    rw [← hclos i, ← hclos (i + 1), show (D (i + 1)).isIrreducible.genericPoint
      = (D i).isIrreducible.genericPoint from heq]

/-- If consecutive members of `z 0, …, z m` satisfy `P`, and `a` and `z m` do, then so do
consecutive members of `z 0, …, z m, a`. -/
private theorem forall_lt_update_succ {α : Type*} (P : α → α → Prop) {m : ℕ} {z : ℕ → α} (a : α)
    (hz : ∀ i < m, P (z (i + 1)) (z i)) (ha : P a (z m)) :
    ∀ i < m + 1, P (Function.update z (m + 1) a (i + 1)) (Function.update z (m + 1) a i) := by
  intro i hi
  by_cases hc : i + 1 ≤ m
  · rw [Function.update_of_ne (show i + 1 ≠ m + 1 by lia),
      Function.update_of_ne (show i ≠ m + 1 by lia)]
    exact hz i (by lia)
  · obtain rfl : i = m := by lia
    rwa [Function.update_self, Function.update_of_ne (show i ≠ i + 1 by lia)]

/-- If `Q i (z i)` for `i ≤ m` and `Q (m + 1) a`, then the members of `z 0, …, z m, a` satisfy `Q`.
-/
private theorem forall_le_update_succ {α : Type*} (Q : ℕ → α → Prop) {m : ℕ} {z : ℕ → α} (a : α)
    (hz : ∀ i ≤ m, Q i (z i)) (ha : Q (m + 1) a) :
    ∀ i ≤ m + 1, Q i (Function.update z (m + 1) a i) := by
  intro i hi
  by_cases hc : i ≤ m
  · rw [Function.update_of_ne (show i ≠ m + 1 by lia)]
    exact hz i hc
  · obtain rfl : i = m + 1 := by lia
    rwa [Function.update_self]

/-- Let `g` be a closed map and `c n ⤳ ⋯ ⤳ c 0` a chain of specializations in its target.  Each
point `a` over `c n` is the first of a chain of specializations over it. -/
private theorem exists_lift_specializes_chain_of_isClosedMap {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {g : α → β} (hg : IsClosedMap g) (n : ℕ) (c : ℕ → β)
    (hstep : ∀ i < n, c (i + 1) ⤳ c i) (a : α) (ha : g a = c n) :
    ∃ z : ℕ → α, z n = a ∧ (∀ i ≤ n, g (z i) = c i) ∧ (∀ i < n, z (i + 1) ⤳ z i) := by
  induction n generalizing a with
  | zero =>
    refine ⟨fun _ ↦ a, rfl, ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
    intro i hi
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    exact ha
  | succ m ih =>
    have hmem : c m ∈ closure ({g a} : Set β) := by
      rw [ha]
      exact (hstep m (by lia)).mem_closure
    obtain ⟨a', ha'mem, ha'⟩ := hg.specializingMap.closure_singleton_subset a hmem
    obtain ⟨z, hzm, hzmap, hzstep⟩ := ih (fun i hi ↦ hstep i (by lia)) a' ha'
    exact ⟨Function.update z (m + 1) a, Function.update_self _ _ _,
      forall_le_update_succ (fun i x ↦ g x = c i) a hzmap ha,
      forall_lt_update_succ (· ⤳ ·) a hzstep (hzm ▸ specializes_iff_mem_closure.mpr ha'mem)⟩

/-- Two chains `L 0, …, L m` and `E 0, …, E e` with `L m = E 0`, in which consecutive members
satisfy `R`, give such a chain of `m + e + 1` members. -/
private theorem exists_chain_append {α : Type*} (R : α → α → Prop) {m e : ℕ} {L E : ℕ → α}
    (hLE : L m = E 0) (hL : ∀ i < m, R (L (i + 1)) (L i)) (hE : ∀ i < e, R (E (i + 1)) (E i)) :
    ∃ Z : ℕ → α, ∀ i < m + e, R (Z (i + 1)) (Z i) := by
  refine ⟨fun i ↦ if i ≤ m then L i else E (i - m), fun i hi ↦ ?_⟩
  rcases lt_trichotomy i m with hc | rfl | hc
  · simpa only [ite_eq_left (Nat.succ_le_of_lt hc), ite_eq_left hc.le] using hL i hc
  · simpa only [ite_eq_right (Nat.not_succ_le_self i), ite_eq_left le_rfl, hLE,
      Nat.add_sub_cancel_left] using hE 0 (by lia)
  · simpa only [ite_eq_right (show ¬ i + 1 ≤ m by lia), ite_eq_right (show ¬ i ≤ m by lia),
      show i + 1 - m = (i - m) + 1 by lia] using hE (i - m) (by lia)

end Chains

/-! ### Extended natural number arithmetic -/

section Arithmetic

/-- An extended natural number above every natural number is `⊤`. -/
private theorem enat_eq_top_of_forall {D : ℕ∞} (h : ∀ n : ℕ, (n : ℕ∞) ≤ D) : D = ⊤ := by
  rcases eq_or_ne D ⊤ with hD | hD
  · exact hD
  · obtain ⟨j, rfl⟩ := ENat.ne_top_iff_exists.mp hD
    exact absurd (h (j + 1)) (by exact_mod_cast Nat.not_succ_le_self j)

/-- If `d + e ≤ D` for all natural numbers `d ≤ A` and `e ≤ r`, then `A + r ≤ D`. -/
private theorem enat_add_le_of_forall_nat {A r D : ℕ∞}
    (key : ∀ d e : ℕ, (d : ℕ∞) ≤ A → (e : ℕ∞) ≤ r → ((d + e : ℕ) : ℕ∞) ≤ D) :
    A + r ≤ D := by
  rcases eq_or_ne A ⊤ with rfl | hA
  · have hD : D = ⊤ := enat_eq_top_of_forall fun n ↦ by
      simpa using key n 0 le_top (by simp)
    simp [hD]
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hA
  rcases eq_or_ne r ⊤ with rfl | hr
  · have hD : D = ⊤ := enat_eq_top_of_forall fun n ↦ by
      refine le_trans ?_ (key m n le_rfl le_top)
      exact_mod_cast Nat.le_add_left n m
    simp [hD]
  obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp hr
  exact_mod_cast key m k le_rfl le_rfl

/-- Let `A, D ≠ ⊥`.  If `d + e ≤ D` for all natural numbers `d ≤ A` and `e ≤ r`, then `A + r ≤ D`.
-/
private theorem withBot_add_le_of_forall_nat {A D : WithBot ℕ∞} {r : ℕ∞} (hA : A ≠ ⊥) (hD : D ≠ ⊥)
    (key : ∀ d e : ℕ, (d : WithBot ℕ∞) ≤ A → (e : ℕ∞) ≤ r → ((d + e : ℕ) : WithBot ℕ∞) ≤ D) :
    A + (r : WithBot ℕ∞) ≤ D := by
  obtain ⟨A, rfl⟩ := WithBot.ne_bot_iff_exists.mp hA
  obtain ⟨D, rfl⟩ := WithBot.ne_bot_iff_exists.mp hD
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  exact enat_add_le_of_forall_nat fun d e hd he ↦ by
    exact_mod_cast key d e (by exact_mod_cast hd) he

end Arithmetic

/-! ### Chains of specializations in an algebraic space -/

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `φ : h_U ⟶ X` be étale with `X` a decent algebraic space.  A chain of specializations
`z n ⤳ ⋯ ⤳ z 0` in `|X|` lifts to `U` if `z 0` does. -/
private theorem exists_chart_specializes_chain {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hdec : IsDecentSpace B S hS X) (U : BigFppfOver B S hS) (φ : yoneda.obj U ⟶ X)
    (hφ : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ)
    (n : ℕ) (z : ℕ → points B S hS X) (u : points B S hS (yoneda.obj U))
    (hu : pointsMap B S hS (yoneda.obj U) φ u = z 0) (hstep : ∀ i < n, z (i + 1) ⤳ z i) :
    ∃ w : ℕ → points B S hS (yoneda.obj U),
      (∀ i ≤ n, pointsMap B S hS (yoneda.obj U) φ (w i) = z i) ∧
      (∀ i < n, w (i + 1) ⤳ w i) := by
  induction n with
  | zero =>
    refine ⟨fun _ ↦ u, ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
    intro i hi
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    exact hu
  | succ m ih =>
    obtain ⟨w, hwmap, hwstep⟩ := ih fun i hi ↦ hstep i (by lia)
    obtain ⟨w', hw'spec, hw'map⟩ := exists_specialization_lift_of_isDecentSpace B S hS _
      hdec _ _ (hstep m (by lia)) U φ hφ (w m) (hwmap m le_rfl)
    exact ⟨Function.update w (m + 1) w',
      forall_le_update_succ (fun i x ↦ pointsMap B S hS (yoneda.obj U) φ x = z i) w' hwmap
        hw'map,
      forall_lt_update_succ (· ⤳ ·) w' hwstep hw'spec⟩

/-- Let `a : h_U ⟶ X` be étale and surjective.  Then it is surjective on points, and the dimension
of `X` is the Krull dimension of the scheme `U`. -/
private theorem surjective_pointsMap_and_dimension_eq {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ X)
    (hSurj : (MorphismProperty.inverseImage (@AlgebraicGeometry.Surjective.{u} :
      MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)).presheaf a)
    (hEt : (MorphismProperty.inverseImage (@AlgebraicGeometry.Etale.{u} :
      MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)).presheaf a) :
    Function.Surjective (pointsMap B S hS (yoneda.obj U) a) ∧
      dimension B S hS X hX = topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj U) := by
  have hpts := (presheafSurjective_iff_isSurjective_yoneda B S hS X hX U a).mp hSurj
  refine ⟨hpts, ?_⟩
  rw [← dimension_eq_of_isEtale_of_isSurjective B S hS (isAlgebraicSpace_yoneda B S hS U) hX a
    ((isEtale_iff_presheaf_of_yoneda B S hS a).mpr hEt) hpts]
  exact dimension_yoneda_eq_topologicalKrullDim B S hS U

/-- Let `f : X ⟶ Y` be locally of finite type, `c` a pair of étale charts of `f` at `x`, and `r` the
transcendence degree of `f` at `x`.  The fibre of the morphism of charts through the point over `x`
has dimension at least `r`. -/
private theorem transcendenceDegree_le_topologicalKrullDim_fiber
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y} (hf : IsLocallyOfFiniteType B S hS f)
    {x : points B S hS X} {r : ℕ∞} (hr : HasTranscendenceDegreeAt B S hS f x r)
    (c : EtaleChartAtPoint B S hS f x) :
    (r : WithBot ℕ∞) ≤ topologicalKrullDim (((BigFppfOver.toScheme B S hS).map c.h).fiber
      ((BigFppfOver.toScheme B S hS).map c.h (c.sourcePoint B S hS))) := by
  have : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map c.h) :=
    hf c.U c.V c.a c.b c.h c.a_etale c.b_etale c.comm
  have hrdeg : residueFieldTranscendenceDegree ((BigFppfOver.toScheme B S hS).map c.h)
      (c.sourcePoint B S hS) = r :=
    (MorphismOfGerms.hasResidueFieldTranscendenceDegree_ofSchemeHom_iff _ _ r).1 (hr c)
  refine le_trans ?_ (topologicalKrullDimAt_le_topologicalKrullDim
    (((BigFppfOver.toScheme B S hS).map c.h).asFiber (c.sourcePoint B S hS)))
  rw [topologicalKrullDimAt_fiber_eq_ringKrullDim_stalk_add_trdeg, ← hrdeg]
  exact le_add_of_nonneg_left ringKrullDim_nonneg_of_nontrivial

/-- Let `c` be a pair of étale charts of `f : X ⟶ Y` at `x`.  A point `t` of the source chart with
the same image in the target chart as the point over `x` goes to a point of `|X|` over `f x`. -/
private theorem pointsMap_pointsMap_chart_eq {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    {x : points B S hS X} (c : EtaleChartAtPoint B S hS f x)
    (t : (BigFppfOver.toScheme B S hS).obj c.U)
    (ht : (BigFppfOver.toScheme B S hS).map c.h t =
      (BigFppfOver.toScheme B S hS).map c.h (c.sourcePoint B S hS)) :
    pointsMap B S hS X f (pointsMap B S hS (yoneda.obj c.U) c.a
      ((schemePointsHomeomorph B S hS c.U).symm t)) = pointsMap B S hS X f x := by
  have hfactor (w : points B S hS (yoneda.obj c.U)) :
      pointsMap B S hS X f (pointsMap B S hS (yoneda.obj c.U) c.a w) =
        pointsMap B S hS (yoneda.obj c.V) c.b
          (pointsMap B S hS (yoneda.obj c.U) (yoneda.map c.h) w) := by
    rw [← pointsMap_comp_apply, ← pointsMap_comp_apply, c.comm]
  have hsource : schemePointsHomeomorph B S hS c.U
      (c.representative.class B S hS (yoneda.obj c.U)) = c.sourcePoint B S hS := by
    rw [EtaleChartAtPoint.sourcePoint, Subsingleton.elim c.point
      (IsLocalRing.closedPoint c.representative.carrier)]
    exact schemePointsHomeomorph_apply B S hS c.U _
  refine Eq.trans ?_ (congrArg (pointsMap B S hS X f) c.maps_to)
  rw [hfactor, hfactor]
  refine congrArg _ ((schemePointsHomeomorph B S hS c.V).injective ?_)
  rw [schemePointsHomeomorph_apply, schemePointsHomeomorph_apply, pointsToScheme_pointsMap_yoneda,
    pointsToScheme_pointsMap_yoneda, ← schemePointsHomeomorph_apply, ← schemePointsHomeomorph_apply,
    Homeomorph.apply_symm_apply, hsource]
  exact ht

/-- Let `φ : h_U ⟶ X` be étale with `X` a decent algebraic space.  Two points of `U` with `t' ⤳ t`
and `t' ≠ t` have images in `|X|` with the same property. -/
private theorem specializes_and_ne_pointsMap_chart {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hdec : IsDecentSpace B S hS X) (U : BigFppfOver B S hS)
    (φ : yoneda.obj U ⟶ X)
    (hφ : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ)
    {t t' : (BigFppfOver.toScheme B S hS).obj U} (hs : t' ⤳ t) (hne : t' ≠ t) :
    pointsMap B S hS (yoneda.obj U) φ ((schemePointsHomeomorph B S hS U).symm t') ⤳
        pointsMap B S hS (yoneda.obj U) φ ((schemePointsHomeomorph B S hS U).symm t) ∧
      pointsMap B S hS (yoneda.obj U) φ ((schemePointsHomeomorph B S hS U).symm t') ≠
        pointsMap B S hS (yoneda.obj U) φ ((schemePointsHomeomorph B S hS U).symm t) := by
  have hs' := hs.map (schemePointsHomeomorph B S hS U).symm.continuous
  refine ⟨hs'.map (continuous_pointsMap B S hS φ), fun heq ↦ hne ?_⟩
  exact ((schemePointsHomeomorph B S hS U).symm.injective
    (eq_of_specializes_of_pointsMap_eq_of_hasFiniteChartFibers B S hS hX
      (hasFiniteChartFibersAtEveryPoint_of_isDecentSpace B S hS hdec) U φ hφ _ _ heq.symm hs')).symm

/-- Let `f : X ⟶ Y` be locally of finite type with `X` decent, and `r` the transcendence degree of
`f` at `x`.  For `e ≤ r` there is a chain of `e` nontrivial specializations in the fibre of `|f|`
through `x`. -/
private theorem exists_specializes_chain_of_le_transcendenceDegree
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hdec : IsDecentSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y}
    (hf : IsLocallyOfFiniteType B S hS f) {x : points B S hS X} {r : ℕ∞}
    (hr : HasTranscendenceDegreeAt B S hS f x r) {e : ℕ} (he : (e : ℕ∞) ≤ r) :
    ∃ E : ℕ → points B S hS X, (∀ i, pointsMap B S hS X f (E i) = pointsMap B S hS X f x) ∧
      ∀ i < e, E (i + 1) ⤳ E i ∧ E (i + 1) ≠ E i := by
  obtain ⟨c⟩ := exists_etaleChartAtPoint B S hS hX hY f x
  let g := (BigFppfOver.toScheme B S hS).map c.h
  let v := g (c.sourcePoint B S hS)
  have : QuasiSober (g.fiber v) := inferInstanceAs (QuasiSober (g.fiber v : Scheme.{u}))
  obtain ⟨ζ, hζstep, hζne⟩ := exists_specializes_chain_of_natCast_le_topologicalKrullDim
    (g.fiber v) e (le_trans (by exact_mod_cast he)
      (transcendenceDegree_le_topologicalKrullDim_fiber B S hS hf hr c))
  have hover (i : ℕ) : g (g.fiberι v (ζ i)) = v := by
    simpa using (g.range_fiberι v ▸ Set.mem_range_self (ζ i) : g.fiberι v (ζ i) ∈ g ⁻¹' {v})
  exact ⟨fun i ↦ pointsMap B S hS (yoneda.obj c.U) c.a
      ((schemePointsHomeomorph B S hS c.U).symm (g.fiberι v (ζ i))),
    fun i ↦ pointsMap_pointsMap_chart_eq B S hS c _ (hover i),
    fun i hi ↦ specializes_and_ne_pointsMap_chart B S hS hX hdec c.U c.a c.a_etale
      ((hζstep i hi).map (g.fiberι v).isEmbedding.continuous)
      ((g.fiberι v).isEmbedding.injective.ne (hζne i hi))⟩

/-- Let `Y` be a decent algebraic space with generic point `y` and of dimension at least `d`.  There
is a chain of at least `d` nontrivial specializations in `|Y|` that begins with `y`. -/
private theorem exists_specializes_chain_of_le_dimension {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y) (hdec : IsDecentSpace B S hS Y) {y : points B S hS Y}
    (hy : IsGenericPoint y Set.univ) {d : ℕ} (hd : (d : WithBot ℕ∞) ≤ dimension B S hS Y hY) :
    ∃ (m : ℕ) (C : ℕ → points B S hS Y), d ≤ m ∧ C m = y ∧
      ∀ i < m, C (i + 1) ⤳ C i ∧ C (i + 1) ≠ C i := by
  obtain ⟨V, b, hbSurj, hbEt⟩ := hY.exists_atlas
  rw [(surjective_pointsMap_and_dimension_eq B S hS hY V b hbSurj hbEt).2] at hd
  obtain ⟨v, hvstep, hvne⟩ := exists_specializes_chain_of_natCast_le_topologicalKrullDim _ d hd
  let C : ℕ → points B S hS Y := fun i ↦
    pointsMap B S hS (yoneda.obj V) b ((schemePointsHomeomorph B S hS V).symm (v i))
  have hC (i : ℕ) (hi : i < d) : C (i + 1) ⤳ C i ∧ C (i + 1) ≠ C i :=
    specializes_and_ne_pointsMap_chart B S hS hY hdec V b hbEt (hvstep i hi) (hvne i hi)
  by_cases hdy : C d = y
  · exact ⟨d, C, le_rfl, hdy, hC⟩
  · exact ⟨d + 1, Function.update C (d + 1) y, by lia, Function.update_self _ _ _,
      forall_lt_update_succ (fun a b ↦ a ⤳ b ∧ a ≠ b) y hC
        ⟨hy.specializes (Set.mem_univ _), Ne.symm hdy⟩⟩

/-- A decent algebraic space `X` with a chain of `n` nontrivial specializations in `|X|` has
dimension at least `n`. -/
private theorem natCast_le_dimension_of_chain {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hdec : IsDecentSpace B S hS X) {n : ℕ}
    {z : ℕ → points B S hS X} (hz : ∀ i < n, z (i + 1) ⤳ z i ∧ z (i + 1) ≠ z i) :
    (n : WithBot ℕ∞) ≤ dimension B S hS X hX := by
  obtain ⟨U, a, haSurj, haEt⟩ := hX.exists_atlas
  obtain ⟨hsurj, hdim⟩ := surjective_pointsMap_and_dimension_eq B S hS hX U a haSurj haEt
  obtain ⟨w₀, hw₀⟩ := hsurj (z 0)
  obtain ⟨w, hwmap, hwstep⟩ := exists_chart_specializes_chain B S hS hdec U a haEt n z w₀ hw₀
    fun i hi ↦ (hz i hi).1
  rw [hdim]
  refine natCast_le_topologicalKrullDim_of_chain n (fun i ↦ schemePointsHomeomorph B S hS U (w i))
    (fun i hi ↦ (hwstep i hi).map (schemePointsHomeomorph B S hS U).continuous) fun i hi heq ↦ ?_
  refine (hz i hi).2 ?_
  rw [← hwmap (i + 1) (by lia), ← hwmap i (by lia), (schemePointsHomeomorph B S hS U).injective heq]

/-- An algebraic space with a point has dimension other than `-∞`. -/
private theorem dimension_ne_bot {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (x : points B S hS X) : dimension B S hS X hX ≠ ⊥ := by
  obtain ⟨U, a, haSurj, haEt⟩ := hX.exists_atlas
  obtain ⟨hsurj, hdim⟩ := surjective_pointsMap_and_dimension_eq B S hS hX U a haSurj haEt
  obtain ⟨w, -⟩ := hsurj x
  rw [hdim]
  exact fun hb ↦ ((topologicalKrullDim_eq_bot_iff_isEmpty _).mp hb).false
    (schemePointsHomeomorph B S hS U w)

/-- A dominant morphism takes a generic point of its source to a generic point of its target. -/
private theorem isGenericPoint_pointsMap_of_isDominant {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : X ⟶ Y} (hf : IsDominant B S hS f) {x : points B S hS X}
    (hx : IsGenericPoint x Set.univ) : IsGenericPoint (pointsMap B S hS X f x) Set.univ := by
  refine Set.eq_univ_of_univ_subset ?_
  rw [← hf.closure_eq]
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨ξ, rfl⟩
  exact ((hx.specializes (Set.mem_univ ξ)).map (continuous_pointsMap B S hS f)).mem_closure

/-! ### The dimension formula -/

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
  (hY : IsAlgebraicSpace B S hS Y)
  (hYN : HasEtaleLocalProperty B S hS Y fun T : Scheme.{u} ↦ IsLocallyNoetherian T)
  (hXdec : IsDecentSpace B S hS X)

include hYN hXdec in
/-- Let `f : X ⟶ Y` be a morphism locally of finite type of algebraic spaces over `S` with `X`
decent and `Y` locally Noetherian, and `x` a generic point of `X`.  If `f` has transcendence degree
`r` at `x`, then `dim X ≤ dim Y + r`. -/
@[stacks 0EDC "the dimension inequality"]
theorem dimension_le_dimension_add_transcendenceDegree {f : X ⟶ Y}
    (hf : IsLocallyOfFiniteType B S hS f) {x : points B S hS X} (hx : IsGenericPoint x Set.univ)
    (r : ℕ∞) (hr : HasTranscendenceDegreeAt B S hS f x r) :
    dimension B S hS X hX ≤ dimension B S hS Y hY + (r : WithBot ℕ∞) := by
  have hdeg := (residueFieldTranscendenceDegreeAt_eq_iff B S hS f hX hY x r).2 hr
  have hgeneric (z : points B S hS X) :
      genericResidueFieldTranscendenceDegreeAt B S hS f z ≤ r := by
    refine iSup_le fun ξ ↦ ?_
    rw [← eq_of_specializes_of_localRingDimension_eq_zero B S hS hX hXdec ξ.2.2 x
      (hx.specializes (Set.mem_univ ξ.1))]
    exact hdeg.le
  rw [dimension_eq_iSup_localRingDimension B S hS X hX]
  refine iSup_le fun z ↦ ?_
  have hYdim : (localRingDimension B S hS (pointsMap B S hS X f z) : WithBot ℕ∞) ≤
      dimension B S hS Y hY := by
    rw [dimension_eq_iSup_localRingDimension B S hS Y hY]
    exact le_iSup_of_le (pointsMap B S hS X f z) le_rfl
  calc (localRingDimension B S hS z : WithBot ℕ∞)
      ≤ (localRingDimension B S hS z : WithBot ℕ∞) +
          (residueFieldTranscendenceDegreeAt B S hS f z : WithBot ℕ∞) :=
        le_add_of_nonneg_right (by simp)
    _ ≤ (localRingDimension B S hS (pointsMap B S hS X f z) : WithBot ℕ∞) +
          (genericResidueFieldTranscendenceDegreeAt B S hS f z : WithBot ℕ∞) :=
        localRingDimension_add_residueFieldTranscendenceDegree_le B S hS f hX hY hYN hf z
    _ ≤ dimension B S hS Y hY + (r : WithBot ℕ∞) :=
        add_le_add hYdim (WithBot.coe_le_coe.mpr (hgeneric z))

include hYN hXdec in
/-- Let `f : X ⟶ Y` be a proper dominant morphism of decent algebraic spaces over `S` with `Y`
locally Noetherian, and `x` a generic point of `X`.  If `f` has transcendence degree `r` at `x`,
then `dim X = dim Y + r`. -/
@[stacks 0EDC "equality for a proper morphism"]
theorem dimension_eq_dimension_add_transcendenceDegree (hYdec : IsDecentSpace B S hS Y) {f : X ⟶ Y}
    (hdom : IsDominant B S hS f) (hf : IsProper B S hS f) {x : points B S hS X}
    (hx : IsGenericPoint x Set.univ) (r : ℕ∞) (hr : HasTranscendenceDegreeAt B S hS f x r) :
    dimension B S hS X hX = dimension B S hS Y hY + (r : WithBot ℕ∞) := by
  refine le_antisymm (dimension_le_dimension_add_transcendenceDegree B S hS hX hY hYN hXdec
    hf.2.1.1 hx r hr) (withBot_add_le_of_forall_nat
      (dimension_ne_bot B S hS hY (pointsMap B S hS X f x)) (dimension_ne_bot B S hS hX x)
        fun d e hd he ↦ ?_)
  obtain ⟨m, C, hdm, hCm, hC⟩ := exists_specializes_chain_of_le_dimension B S hS hY hYdec
    (isGenericPoint_pointsMap_of_isDominant B S hS hdom hx) hd
  obtain ⟨E, hEmap, hE⟩ := exists_specializes_chain_of_le_transcendenceDegree B S hS hX hXdec hY
    hf.2.1.1 hr he
  obtain ⟨L, hLm, hLmap, hL⟩ := exists_lift_specializes_chain_of_isClosedMap
    (isClosed_of_universallyClosed B S hS hY f hf.2.2) m C (fun i hi ↦ (hC i hi).1) (E 0)
    (by rw [hEmap 0, hCm])
  obtain ⟨Z, hZ⟩ := exists_chain_append (fun a b ↦ a ⤳ b ∧ a ≠ b) hLm
    (fun i hi ↦ ⟨hL i hi, fun heq ↦ (hC i hi).2 (by
      rw [← hLmap (i + 1) (by lia), ← hLmap i (by lia), heq])⟩) hE
  refine le_trans ?_ (natCast_le_dimension_of_chain B S hS hX hXdec hZ)
  exact_mod_cast Nat.add_le_add_right hdm e

end AlgebraicGeometry.Space
