/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertibleFunctions/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Topology.NoetherianSpace
public import Preliminaries.CommutativeAlgebra.NormalExtension.Basic
public import Preliminaries.Topology.Irreducible.GenericPoints
public import SchemeTheory.Varieties.NormalizationBaseChange.Basic

/-!
# Invertible functions on an open subscheme of a normal scheme

Let `X` be a normal integral Noetherian scheme on which every invertible global function is a
constant from a field `k`, and let `U` be a nonempty open subset.  The group of invertible functions
on `U` modulo `k^*` is finitely generated.

## Main results

* `Group.fg_of_injective`: a commutative group that embeds in a finitely generated commutative group
  is finitely generated.
* `Group.fg_quotient_of_ker_eq`: the quotient by the kernel of a homomorphism to a finitely
  generated commutative group is finitely generated.
* `Group.fg_units_quotient_of_injective`: finite generation of the units modulo constants passes to
  subrings.
* `AlgebraicGeometry.finite_coheight_eq_one_of_notMem`: a nonempty open subset of a Noetherian
  irreducible scheme misses only finitely many points of codimension one.
* `AlgebraicGeometry.exists_units_germ_top_eq_of_forall_ord_eq_zero`: an invertible function on a
  nonempty open subset without zeros and poles outside it extends to an invertible global function.
* `AlgebraicGeometry.fg_units_quotient_of_constant_globalUnits`: finite generation of the invertible
  functions on a nonempty open subset modulo the constants.

## References

* [Stacks Project, Tag 04L4](https://stacks.math.columbia.edu/tag/04L4)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite Order

universe u

/-- A commutative group that embeds in a finitely generated commutative group is finitely
generated. -/
theorem Group.fg_of_injective {G A : Type*} [CommGroup G] [CommGroup A] [Group.FG A]
    {ψ : G →* A} (hψ : Function.Injective ψ) : Group.FG G := by
  have hA : Module.Finite ℤ (Additive A) :=
    Module.Finite.iff_addGroup_fg.mpr (inferInstance : AddGroup.FG (Additive A))
  have hN : IsNoetherian ℤ (Additive A) := isNoetherian_of_isNoetherianRing_of_finite _ _
  have hlin : Function.Injective (AddMonoidHom.toIntLinearMap (MonoidHom.toAdditive ψ)) := hψ
  exact (GroupFG.iff_add_fg (G := G)).mpr
    (Module.Finite.iff_addGroup_fg.mp (Module.Finite.of_injective _ hlin))

/-- If a homomorphism from a commutative group to a finitely generated commutative group has kernel
`H`, then the quotient by `H` is finitely generated. -/
theorem Group.fg_quotient_of_ker_eq {G A : Type*} [CommGroup G] [CommGroup A] [Group.FG A]
    (ψ : G →* A) {H : Subgroup G} (hH : ψ.ker = H) : Group.FG (G ⧸ H) := by
  subst hH
  exact Group.fg_of_injective (ψ := QuotientGroup.kerLift ψ) (QuotientGroup.kerLift_injective ψ)

/-- Let `A → B` be an injective homomorphism of commutative `R`-algebras.  If the group of units of
`B` modulo the image of `R^*` is finitely generated, then so is the group of units of `A` modulo the
image of `R^*`. -/
theorem Group.fg_units_quotient_of_injective {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    (φ : R →+* A) (m : A →+* B) (hm : Function.Injective m)
    [Group.FG (Bˣ ⧸ (Units.map (m.comp φ).toMonoidHom).range)] :
    Group.FG (Aˣ ⧸ (Units.map φ.toMonoidHom).range) := by
  let μ : Aˣ →* Bˣ := Units.map m.toMonoidHom
  refine Group.fg_quotient_of_ker_eq
    ((QuotientGroup.mk' (Units.map (m.comp φ).toMonoidHom).range).comp μ) ?_
  have hrange : (Units.map (m.comp φ).toMonoidHom).range =
      (Units.map φ.toMonoidHom).range.map μ :=
    (MonoidHom.map_range μ (Units.map φ.toMonoidHom)).symm
  rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk', hrange]
  exact Subgroup.comap_map_eq_self_of_injective (Units.map_injective hm) _

namespace AlgebraicGeometry

/-- A nonempty open subset of an irreducible scheme with Noetherian underlying space misses only
finitely many points of codimension one. -/
theorem finite_coheight_eq_one_of_notMem {X : Scheme.{u}} [IrreducibleSpace X]
    [NoetherianSpace X] (U : X.Opens) (hU : (U : Set X).Nonempty) :
    {z : X | z ∉ U ∧ coheight z = 1}.Finite := by
  classical
  set Z : Set X := (U : Set X)ᶜ
  have hZc : IsClosed Z := U.isOpen.isClosed_compl
  have : QuasiSober ↥Z := hZc.isClosedEmbedding_subtypeVal.quasiSober
  have hfinZ : (genericPoints ↥Z).Finite :=
    genericPoints.finite NoetherianSpace.finite_irreducibleComponents
  have hgen : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using hU)
  refine Set.Finite.subset (hfinZ.image Subtype.val) ?_
  rintro z ⟨hzU, hzc⟩
  refine ⟨⟨z, hzU⟩, ?_, rfl⟩
  refine (mem_genericPoints_iff_forall_specializes_eq _).2 fun y hy ↦ ?_
  by_contra hne
  have hspec : (y : X) ⤳ z := hy.map continuous_subtype_val
  have hzy : z < (y : X) := by
    refine lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hspec, fun hge ↦ ?_⟩
    exact hne (Subtype.ext (hspec.antisymm (Scheme.le_iff_specializes.mp hge)).eq)
  have hylt : (y : X) < genericPoint X := by
    refine lt_iff_le_not_ge.mpr
      ⟨Scheme.le_iff_specializes.mpr (genericPoint_specializes _), fun hge ↦ ?_⟩
    exact y.2 (((genericPoint_specializes (y : X)).antisymm
      (Scheme.le_iff_specializes.mp hge)).eq ▸ hgen)
  have h₁ : 1 ≤ coheight (y : X) := le_add_self.trans (Order.coheight_add_one_le hylt)
  have h₂ : coheight (y : X) + 1 ≤ 1 := hzc ▸ Order.coheight_add_one_le hzy
  have h₃ : (1 + 1 : ℕ∞) ≤ 1 := le_trans (by gcongr) h₂
  exact absurd h₃ (by decide)

/-- The germ at the generic point of an invertible section over a nonempty open subset is
nonzero. -/
private theorem germ_genericPoint_unit_ne_zero {X : Scheme.{u}} [IsIntegral X] {U : X.Opens}
    (hgen : genericPoint X ∈ U) (a : Γ(X, U)ˣ) :
    X.presheaf.germ U (genericPoint X) hgen (a : Γ(X, U)) ≠ 0 := by
  have : Nonempty U := ⟨⟨_, hgen⟩⟩
  simp [map_ne_zero_iff, germ_injective_of_isIntegral X (U := U) (genericPoint X) hgen]

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- If two rational functions have product `1` and one has order zero at a point, then so has the
other. -/
private theorem ord_eq_zero_of_mul_eq_one {a b : X.functionField} (hab : a * b = 1) {x : X}
    (ha : X.ord a x = 0) : X.ord b x = 0 := by
  have hone : X.ord (1 : X.functionField) x = 0 := by
    by_cases hx : coheight x = 1
    · simp [Scheme.ord_eq_ordHom_of_coheight_eq_one hx]
    · exact Scheme.ord_eq_zero_of_coheight_neq_one hx _
  have hmul := Scheme.ord_mul (x := x) (left_ne_zero_of_mul_eq_one hab)
    (right_ne_zero_of_mul_eq_one hab)
  rwa [hab, hone, ha, zero_add, eq_comm] at hmul

/-- Let `X` be a normal integral locally Noetherian scheme and let `U` be a nonempty open subset.
An invertible section over `U` whose order of vanishing is zero at every point of codimension one
outside `U` is the restriction of an invertible global section. -/
theorem exists_units_germ_top_eq_of_forall_ord_eq_zero
    (hnorm : ∀ U : X.affineOpens, IsIntegrallyClosed Γ(X, U.1))
    {U : X.Opens} (hgen : genericPoint X ∈ U) (u : Γ(X, U)ˣ)
    (h : ∀ z : X, z ∉ U → coheight z = 1 →
      X.ord (X.presheaf.germ U (genericPoint X) hgen (u : Γ(X, U))) z = 0) :
    ∃ s : Γ(X, ⊤)ˣ, X.presheaf.germ ⊤ (genericPoint X) trivial (s : Γ(X, ⊤))
      = X.presheaf.germ U (genericPoint X) hgen (u : Γ(X, U)) := by
  have hne : Nonempty U := ⟨⟨_, hgen⟩⟩
  let γ := X.presheaf.germ U (genericPoint X) hgen
  have hprod : γ u * γ (u⁻¹ : Γ(X, U)ˣ) = 1 := by rw [← map_mul, u.mul_inv, map_one]
  have hord (z : X) (hz : coheight z = 1) : X.ord (γ u) z = 0 := by
    by_cases hzU : z ∈ U
    · exact Scheme.ord_of_isUnit u.isUnit hzU
    · exact h z hzU hz
  obtain ⟨s, hs⟩ := exists_germ_top_eq_of_forall_zero_le_ord hnorm
    (germ_genericPoint_unit_ne_zero hgen u) fun z hz ↦ (hord z hz).ge
  obtain ⟨t, ht⟩ := exists_germ_top_eq_of_forall_zero_le_ord hnorm
    (germ_genericPoint_unit_ne_zero hgen u⁻¹)
    fun z hz ↦ (ord_eq_zero_of_mul_eq_one hprod (hord z hz)).ge
  have hst : s * t = 1 := by
    refine germ_injective_of_isIntegral X (U := (⊤ : X.Opens)) (genericPoint X) trivial ?_
    rw [map_mul, map_one, hs, ht]
    exact hprod
  exact ⟨⟨s, t, hst, by rwa [mul_comm]⟩, hs⟩

/-- The orders of vanishing of the invertible sections over a nonempty open subset `U` at the points
of codimension one outside `U`. -/
private noncomputable def unitsOrd {U : X.Opens} (hgen : genericPoint X ∈ U) :
    Γ(X, U)ˣ →* ({z : X | z ∉ U ∧ coheight z = 1} → Multiplicative ℤ) :=
  MonoidHom.mk' (fun a z ↦ Multiplicative.ofAdd
    (X.ord (X.presheaf.germ U (genericPoint X) hgen (a : Γ(X, U))) z.1)) fun a b ↦ by
      funext z
      rw [Pi.mul_apply, ← ofAdd_add, Units.val_mul, map_mul,
        Scheme.ord_mul (germ_genericPoint_unit_ne_zero hgen a)
          (germ_genericPoint_unit_ne_zero hgen b)]

/-- An invertible section over `U` is in the kernel of `unitsOrd` if and only if it has order zero
at every point of codimension one outside `U`. -/
private theorem unitsOrd_eq_one_iff {U : X.Opens} (hgen : genericPoint X ∈ U) (a : Γ(X, U)ˣ) :
    unitsOrd hgen a = 1 ↔ ∀ z : X, z ∉ U → coheight z = 1 →
      X.ord (X.presheaf.germ U (genericPoint X) hgen (a : Γ(X, U))) z = 0 :=
  ⟨fun h z hzU hz ↦ congrArg Multiplicative.toAdd (congrFun h ⟨z, hzU, hz⟩),
    fun h ↦ funext fun z ↦ congrArg Multiplicative.ofAdd (h z.1 z.2.1 z.2.2)⟩

/-- **Stacks Project, Tag 04L4** for a normal scheme whose invertible global functions are constant.
Let `X` be a normal integral locally Noetherian scheme with Noetherian underlying space, and let
`k → Γ(X, ⊤)` be a homomorphism from a field such that every invertible global function comes from
`k`.  For every nonempty open subset `U`, the group of invertible functions on `U` modulo `k^*` is
finitely generated. -/
theorem fg_units_quotient_of_constant_globalUnits [NoetherianSpace X]
    (hnorm : ∀ V : X.affineOpens, IsIntegrallyClosed Γ(X, V.1))
    {k : Type u} [Field k] (φ : k →+* Γ(X, ⊤))
    (hφ : ∀ s : Γ(X, ⊤)ˣ, s ∈ (Units.map φ.toMonoidHom).range)
    {U : X.Opens} (hgen : genericPoint X ∈ U) :
    Group.FG (Γ(X, U)ˣ ⧸ (Units.map
      (((X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp φ)).toMonoidHom).range) := by
  have hne : Nonempty U := ⟨⟨_, hgen⟩⟩
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  have : Finite {z : X | z ∉ U ∧ coheight z = 1} :=
    finite_coheight_eq_one_of_notMem U ⟨genericPoint X, hgen⟩
  have hres := X.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) (genericPoint X) hgen
  refine Group.fg_quotient_of_ker_eq (unitsOrd hgen) (Subgroup.ext fun a ↦ ?_)
  rw [MonoidHom.mem_ker, unitsOrd_eq_one_iff]
  constructor
  · intro ha
    obtain ⟨s, hs⟩ := exists_units_germ_top_eq_of_forall_ord_eq_zero hnorm hgen a ha
    obtain ⟨c, rfl⟩ := hφ s
    exact ⟨c, Units.ext (germ_injective_of_isIntegral X (genericPoint X) hgen
      ((hres _).trans hs))⟩
  · rintro ⟨c, rfl⟩ z - -
    refine (congrArg (X.ord · z) (hres (φ c))).trans ?_
    exact Scheme.ord_of_isUnit (U := (⊤ : X.Opens)) ((Units.map φ.toMonoidHom c).isUnit) trivial

end AlgebraicGeometry
