/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LiftInvertible/NilpotentUnits.lean and
StacksFrontier/AlgebraicGeometry/LiftInvertible/StarCover.lean and
StacksFrontier/AlgebraicGeometry/LiftInvertible/StarCoverReducible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; three files in one, reduced to the
declarations that this library needs; proofs; names of modules.
-/
module

public import SchemeTheory.Varieties.LiftInvertible.DisjointCover
public import SchemeTheory.Varieties.LiftInvertible.PuncturedChart
public import SchemeTheory.Varieties.PicSurjectiveFinite.Basic

/-!
# Lifting invertible sheaves along surjective closed immersions

Let `i : Z ⟶ X` be a surjective closed immersion into a scheme whose underlying space is Noetherian
of dimension at most one. Every invertible sheaf `L` on `Z` is the pullback of one on `X`.

There is an open subset `V` of `X`, over which `L` is trivial, and a cover of `X` by open sets
`chart p` over which `L` is trivial, such that two of them meet inside `V` and `V ⊓ chart p` is
affine. The units that compare the generators over `V` and over `chart p` lift to `V ⊓ chart p`,
and their quotients are transition functions on `X`.

## Main definitions

* `DCAG.PicFinite.ChartData.liftedChartData`: the transition functions on `X` given by lifts of the
  units on the sets `V ⊓ chart p`.

## Main results

* `DCAG.LiftInvertible.exists_units_val_app_eq`: units lift along a closed immersion over an affine
  open subset, if the kernel there consists of nilpotent elements.
* `DCAG.LiftInvertible.exists_chartData_isAffineOpen_inf_of_topologicalKrullDim_le_one`: the
  cover.
* `DCAG.LiftInvertible.exists_modulePullback_iso_of_surjective`: invertible sheaves lift.

## References

* [Stacks, Tag 09NY]
* [SGA, 1 IX 1.7], [SGA, 3 X 2.1]
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite Set TopologicalSpace Topology
open RingedSpaceModuleAdjunction
open DCAG.SheafOfModules

universe u

variable {X Z : Scheme.{u}}

namespace DCAG.LiftInvertible

/-! ### Lifting units -/

/-- If the kernel of a surjective homomorphism of commutative rings consists of nilpotent elements,
then every unit of the target is the image of a unit. -/
theorem exists_isUnit_of_ker_le_nilradical {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (hsurj : Function.Surjective φ) (hker : RingHom.ker φ ≤ nilradical A) {b : B}
    (hb : IsUnit b) : ∃ a : A, IsUnit a ∧ φ a = b := by
  obtain ⟨a, ha⟩ := hsurj b
  obtain ⟨a', ha'⟩ := hsurj (↑hb.unit⁻¹ : B)
  have hmem : a * a' - 1 ∈ RingHom.ker φ := by simp [RingHom.mem_ker, ha, ha']
  have hu := (mem_nilradical.mp (hker hmem)).isUnit_one_add
  rw [add_sub_cancel] at hu
  exact ⟨a, isUnit_of_mul_isUnit_left hu, ha⟩

/-- The kernel of a surjective quasi-compact morphism lies in the nilradical. -/
theorem ker_le_nilradical_of_surjective (i : Z ⟶ X) [QuasiCompact i]
    (hsurj : Function.Surjective i.base) : i.ker ≤ X.nilradical := by
  have hsupp : i.ker.support = ⊤ := TopologicalSpace.Closeds.ext <| by
    rw [Scheme.Hom.support_ker, hsurj.range_eq, closure_univ, Closeds.coe_top]
  refine (Scheme.IdealSheafData.le_radical _).trans_eq ?_
  rw [← Scheme.IdealSheafData.vanishingIdeal_support, hsupp,
    Scheme.IdealSheafData.vanishingIdeal_top]

/-- Let `i : Z ⟶ X` be a closed immersion and `U` an affine open subset of `X` over which the kernel
of `i` consists of nilpotent elements. Then every unit of `Γ(Z, i⁻¹U)` lifts to a unit of
`Γ(X, U)`. -/
theorem exists_units_val_app_eq (i : Z ⟶ X) [IsClosedImmersion i] {U : X.Opens}
    (hU : IsAffineOpen U) (hker : RingHom.ker (i.app U).hom ≤ nilradical Γ(X, U))
    (v : Γ(Z, i ⁻¹ᵁ U)ˣ) : ∃ w : Γ(X, U)ˣ, (i.app U).hom w.val = v.val := by
  obtain ⟨a, ha, hav⟩ :=
    exists_isUnit_of_ker_le_nilradical (i.app U).hom (i.app_surjective U hU) hker v.isUnit
  exact ⟨ha.unit, by simpa using hav⟩

/-- The homomorphism on the units of the sections over `W` given by `i`. -/
noncomputable def appUnits (i : Z ⟶ X) (W : X.Opens) :
    (Γ(X, W))ˣ →* ((_root_.structureSheaf Z.toRingedSpace.sheaf).obj.obj (op (i ⁻¹ᵁ W)))ˣ :=
  Units.map (DCAG.PicFinite.pull i W).toMonoidHom

/-- The homomorphisms on units given by `i` commute with restriction. -/
theorem map_appUnits (i : Z ⟶ X) {W W' : X.Opens} (h : W' ≤ W) (a : (Γ(X, W))ˣ) :
    Units.map ((_root_.structureSheaf Z.toRingedSpace.sheaf).obj.map
        (homOfLE ((Opens.map i.base).map (homOfLE h)).le).op).hom (appUnits i W a) =
      appUnits i W' (Units.map (X.presheaf.map (homOfLE h).op).hom a) :=
  Units.ext (DCAG.PicFinite.pull_restrict i h a.val)

/-- Let `i` be a surjective closed immersion. Then every unit over the inverse image of an affine
open subset lifts. -/
theorem exists_appUnits_eq_of_surjective (i : Z ⟶ X) [IsClosedImmersion i]
    (hsurj : Function.Surjective i)
    {U : X.Opens} (hU : IsAffineOpen U)
    (v : ((_root_.structureSheaf Z.toRingedSpace.sheaf).obj.obj (op (i ⁻¹ᵁ U)))ˣ) :
    ∃ w : (Γ(X, U))ˣ, appUnits i U w = v := by
  have hker : RingHom.ker (i.app U).hom ≤ nilradical Γ(X, U) := by
    rw [← Scheme.Hom.ker_apply i ⟨U, hU⟩]
    exact ker_le_nilradical_of_surjective i hsurj ⟨U, hU⟩
  obtain ⟨w, hw⟩ := exists_units_val_app_eq i hU hker v
  exact ⟨w, Units.ext hw⟩

end DCAG.LiftInvertible

/-! ### Transition functions from lifted units -/

namespace DCAG.PicFinite.ChartData

open DCAG.LiftInvertible

variable {i : Z ⟶ X} {V : X.Opens} {L : Z.Modules} (C : ChartData i V L)
  (unit : ∀ p : X, (Γ(X, V ⊓ C.chart p))ˣ)

/-- The restriction of the unit `unit p` to an open subset of `V ⊓ chart p`. -/
noncomputable def restrictUnit (p : X) {W : X.Opens} (hV : W ≤ V) (hp : W ≤ C.chart p) :
    (Γ(X, W))ˣ :=
  Units.map (X.presheaf.map (homOfLE (le_inf hV hp)).op).hom (unit p)

/-- The restriction of a unit to `W` restricts to its restriction to `W' ≤ W`. -/
theorem map_restrictUnit (p : X) {W W' : X.Opens} (hV : W ≤ V) (hp : W ≤ C.chart p)
    (h : W' ≤ W) :
    Units.map (X.presheaf.map (homOfLE h).op).hom (C.restrictUnit unit p hV hp) =
      C.restrictUnit unit p (h.trans hV) (h.trans hp) := by
  refine Units.ext ?_
  have hcomp : X.presheaf.map (homOfLE (le_inf hV hp)).op ≫ X.presheaf.map (homOfLE h).op =
      X.presheaf.map (homOfLE (le_inf (h.trans hV) (h.trans hp))).op := by
    rw [← X.presheaf.map_comp]
    congr 1
  exact congrArg (fun q ↦ (CommRingCat.Hom.hom q) (unit p).val) hcomp

open Classical in
/-- The quotient of the units `unit p` and `unit q` over an open subset of `V`, and one over other
open sets. -/
noncomputable def unitTransition (p q : X) (W : X.Opens) (hp : W ≤ C.chart p)
    (hq : W ≤ C.chart q) : (Γ(X, W))ˣ :=
  if h : W ≤ V then C.restrictUnit unit p h hp / C.restrictUnit unit q h hq else 1

/-- Over an open subset of `V` the transition function is the quotient of the two units. -/
theorem unitTransition_of_le (p q : X) (W : X.Opens) (hp : W ≤ C.chart p) (hq : W ≤ C.chart q)
    (h : W ≤ V) :
    C.unitTransition unit p q W hp hq =
      C.restrictUnit unit p h hp / C.restrictUnit unit q h hq :=
  dite_eq_left h

/-- Over an open set that is not contained in `V` the transition function is one. -/
theorem unitTransition_of_not_le (p q : X) (W : X.Opens) (hp : W ≤ C.chart p)
    (hq : W ≤ C.chart q) (h : ¬ W ≤ V) : C.unitTransition unit p q W hp hq = 1 :=
  dite_eq_right h

/-- The transition function from a chart to itself is one. -/
theorem unitTransition_self (p : X) (W : X.Opens) (hp hq : W ≤ C.chart p) :
    C.unitTransition unit p p W hp hq = 1 := by
  by_cases h : W ≤ V
  · rw [C.unitTransition_of_le unit p p W hp hq h, div_self']
  · exact C.unitTransition_of_not_le unit p p W hp hq h

/-- The quotients of the units `unit p` are a cocycle of transition functions on `X`. -/
noncomputable def unitTransitionCocycle : UnitTransitionCocycle X.toRingedSpace C.chart where
  transition := C.unitTransition unit
  restrict {p q W W'} hp hq h := by
    by_cases hW : W ≤ V
    · rw [C.unitTransition_of_le unit p q W hp hq hW,
        C.unitTransition_of_le unit p q W' (h.trans hp) (h.trans hq) (h.trans hW), map_div,
        ← C.map_restrictUnit unit p hW hp h, ← C.map_restrictUnit unit q hW hq h]
    · obtain rfl := C.eq_of_not_le hp hq hW
      rw [C.unitTransition_self, C.unitTransition_self, map_one]
  symm p q W hp hq := by
    by_cases h : W ≤ V
    · rw [C.unitTransition_of_le unit q p W hq hp h, C.unitTransition_of_le unit p q W hp hq h,
        inv_div]
    · rw [C.unitTransition_of_not_le unit q p W hq hp h,
        C.unitTransition_of_not_le unit p q W hp hq h, inv_one]
  cocycle p q r W hp hq hr := by
    by_cases h : W ≤ V
    · rw [C.unitTransition_of_le unit q r W hq hr h, C.unitTransition_of_le unit p q W hp hq h,
        C.unitTransition_of_le unit p r W hp hr h]
      exact div_mul_div_cancel' _ _ _
    · rw [C.unitTransition_of_not_le unit q r W hq hr h,
        C.unitTransition_of_not_le unit p q W hp hq h,
        C.unitTransition_of_not_le unit p r W hp hr h, one_mul]

variable {unit} (g : GeneratorSections Z.toRingedSpace L (i ⁻¹ᵁ V))
  (hunit : ∀ p : X, appUnits i (V ⊓ C.chart p) (unit p) =
    generatorRatioUnit (X := Z.toRingedSpace) L (i ⁻¹ᵁ (V ⊓ C.chart p))
      (generatorRestrict (X := Z.toRingedSpace) L
        ((Opens.map i.base).map (homOfLE (inf_le_left : V ⊓ C.chart p ≤ V))).le g)
      (generatorRestrict (X := Z.toRingedSpace) L
        ((Opens.map i.base).map (homOfLE (inf_le_right : V ⊓ C.chart p ≤ C.chart p))).le
        (C.generator p)))

include hunit

/-- If the unit `unit p` lifts the ratio of the generators over `V` and over `chart p`, then so does
its restriction. -/
theorem appUnits_restrictUnit (p : X) {W : X.Opens} (hV : W ≤ V) (hp : W ≤ C.chart p) :
    appUnits i W (C.restrictUnit unit p hV hp) =
      generatorRatioUnit (X := Z.toRingedSpace) L (i ⁻¹ᵁ W)
        (generatorRestrict (X := Z.toRingedSpace) L ((Opens.map i.base).map (homOfLE hV)).le g)
        (generatorRestrict (X := Z.toRingedSpace) L ((Opens.map i.base).map (homOfLE hp)).le
          (C.generator p)) := by
  rw [restrictUnit, ← map_appUnits i (le_inf hV hp), hunit p,
    ← generatorRatioUnit_restrict (X := Z.toRingedSpace) L]
  exact congrArg₂ (generatorRatioUnit (X := Z.toRingedSpace) L (i ⁻¹ᵁ W))
    (generatorRestrict_trans (X := Z.toRingedSpace) L _ _ _)
    (generatorRestrict_trans (X := Z.toRingedSpace) L _ _ _)

/-- If each unit `unit p` lifts the ratio of the generators over `V` and over `chart p`, then the
transition functions lift the ratios of the generators over the charts. -/
theorem appUnits_unitTransition (p q : X) (W : X.Opens) (hp : W ≤ C.chart p)
    (hq : W ≤ C.chart q) :
    appUnits i W (C.unitTransition unit p q W hp hq) =
      generatorRatioUnit (X := Z.toRingedSpace) L (i ⁻¹ᵁ W)
        (generatorRestrict (X := Z.toRingedSpace) L ((Opens.map i.base).map (homOfLE hq)).le
          (C.generator q))
        (generatorRestrict (X := Z.toRingedSpace) L ((Opens.map i.base).map (homOfLE hp)).le
          (C.generator p)) := by
  by_cases hW : W ≤ V
  · rw [C.unitTransition_of_le unit p q W hp hq hW, map_div,
      C.appUnits_restrictUnit g hunit p hW hp, C.appUnits_restrictUnit g hunit q hW hq,
      div_eq_mul_inv, ← generatorRatioUnit_symm (X := Z.toRingedSpace) L (i ⁻¹ᵁ W)]
    exact generatorRatioUnit_comp (X := Z.toRingedSpace) L (i ⁻¹ᵁ W) _ _ _
  · obtain rfl := C.eq_of_not_le hp hq hW
    rw [C.unitTransition_self unit p W hp hq, map_one]
    exact (generatorRatioUnit_self (X := Z.toRingedSpace) L (i ⁻¹ᵁ W) _).symm

/-- The charts with the transition functions given by lifts `unit p` of the ratios of the generators
over `V` and over `chart p`. -/
noncomputable def liftedChartData : LiftedChartData i L where
  chart := C.chart
  mem_chart := C.mem_chart
  generator := C.generator
  cocycle := C.unitTransitionCocycle unit
  pull_transition p q W hp hq :=
    (congrArg Units.val (C.appUnits_unitTransition g hunit p q W hp hq)).trans
      (generatorRatioUnit_val (X := Z.toRingedSpace) L (i ⁻¹ᵁ W) _ _)

end DCAG.PicFinite.ChartData

namespace DCAG.LiftInvertible

/-! ### The cover -/

/-- Let `X` be a scheme whose underlying space is Noetherian of dimension at most one, and let `W x`
be an open neighborhood of `x` for every point `x`. Then there are finitely many pairwise disjoint
open sets, each contained in some `W x`, such that every point `x` outside of their union has an
open neighborhood `V ≤ W x` which contains no other such point and whose intersection with the union
is affine. -/
private theorem exists_disjoint_opens_isAffineOpen_punctured [NoetherianSpace X]
    (hdim : topologicalKrullDim X ≤ 1) (W : X → X.Opens) (hW : ∀ x, x ∈ W x) :
    ∃ (A : irreducibleComponents X → X.Opens) (j : irreducibleComponents X → X),
      (∀ C, A C ≤ W (j C)) ∧ Pairwise (Function.onFun Disjoint A) ∧
        ∀ x ∉ ⨆ C, A C, ∃ V : X.Opens, x ∈ V ∧ V ≤ W x ∧
          (∀ y ∈ V, y ∉ ⨆ C, A C → y = x) ∧ IsAffineOpen ((⨆ C, A C) ⊓ V) := by
  obtain ⟨A, j, hAo, hAW, hAcl, hAdisj, hfin, hcl⟩ :=
    DCAG.Topology.Dimension.exists_disjoint_subordinate_opens_of_topologicalKrullDim_le_one
      hdim (W := fun y : X ↦ (W y : Set X)) (fun y ↦ (W y).2) (fun x ↦ ⟨x, hW x⟩)
  let AO (C : irreducibleComponents X) : X.Opens := ⟨A C, hAo C⟩
  have hG : ((⨆ C, AO C : X.Opens) : Set X) = ⋃ C, A C := Opens.coe_iSup _
  refine ⟨AO, j, hAW, fun C C' h ↦ Opens.coe_disjoint.1 (hAdisj h), fun x hx ↦ ?_⟩
  have hxT : x ∈ (⋃ C, A C)ᶜ := fun h ↦ hx (hG.ge h)
  let C : irreducibleComponents X :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  obtain ⟨η, hη⟩ := QuasiSober.sober C.2.1 (isClosed_of_mem_irreducibleComponents _ C.2)
  have hxη : x ∈ closure ({η} : Set X) := hη.symm ▸ mem_irreducibleComponent
  have hηA : η ∈ A C := by
    have h : (closure (A C)).Nonempty := (hAcl C).symm ▸ ⟨x, mem_irreducibleComponent⟩
    obtain ⟨a, ha⟩ := closure_nonempty_iff.1 h
    exact (hη.mem_open_set_iff (hAo C)).2 ⟨a, hAcl C ▸ subset_closure ha, ha⟩
  obtain ⟨V, V', hxV, hVW, hVT, hV', hV'aff⟩ :=
    exists_isAffineOpen_punctured_of_topologicalKrullDim_le_one hdim hfin hcl hxT
      ⟨η, fun h ↦ hxT (mem_iUnion.2 ⟨C, h ▸ hηA⟩), hxη⟩ (W x) (hW x)
  have hV (y) (hy : y ∈ V) (hyG : y ∉ ⨆ C, AO C) : y = x :=
    hVT.subset ⟨hy, fun h ↦ hyG (hG.ge h)⟩
  refine ⟨V, hxV, hVW, hV, ?_⟩
  convert hV'aff
  refine Opens.ext (Subset.antisymm (fun y hy ↦ hV' ▸ ⟨hy.2, fun h ↦ hx (h ▸ hy.1)⟩) fun y hy ↦ ?_)
  rw [hV'] at hy
  exact ⟨by_contra fun h ↦ hy.2 (hV y hy.1 h), hy.1⟩

/-- Let `i : Z ⟶ X` be a finite morphism to a scheme whose underlying space is Noetherian of
dimension at most one, and `L` an invertible sheaf on `Z`. Then there are an open subset `G` of `X`
with a generator of `L` over `i⁻¹G`, and a cover of `X` by open sets with generators of `L` over
their inverse images, such that two of them meet inside `G` and each meets `G` in an affine open
subset. -/
theorem exists_chartData_isAffineOpen_inf_of_topologicalKrullDim_le_one (i : Z ⟶ X)
    [IsFinite i] [NoetherianSpace X] (hdim : topologicalKrullDim X ≤ 1) (L : Z.Modules)
    [IsInvertible Z.presheaf (structureSheafRing Z.toRingedSpace).property L] :
    ∃ (G : X.Opens) (C : DCAG.PicFinite.ChartData i G L)
      (_ : GeneratorSections Z.toRingedSpace L (i ⁻¹ᵁ G)),
      ∀ p : X, IsAffineOpen (G ⊓ C.chart p) := by
  choose W hW hWtriv using DCAG.Divisors.hasTrivializingTargetCover_of_isFinite i L
  have hgen (U : X.Opens) (y : X) (hU : U ≤ W y) :
      GeneratorSections Z.toRingedSpace L (i ⁻¹ᵁ U) :=
    DCAG.Divisors.normChartSourceGenerator i L ⟨U, ⟨restrictIsoUnitOfLE L (P := i ⁻¹ᵁ U)
      (A := i ⁻¹ᵁ W y) (fun _ hx ↦ hU hx) (hWtriv y).some⟩⟩
  obtain ⟨A, j, hAW, hAdisj, hV⟩ := exists_disjoint_opens_isAffineOpen_punctured hdim W hW
  obtain ⟨g⟩ := nonempty_generatorSections_of_pairwise_disjoint (X := Z.toRingedSpace) L
    (fun C ↦ i ⁻¹ᵁ A C) (i ⁻¹ᵁ ⨆ C, A C)
    (fun C ↦ ((Opens.map i.base).map (homOfLE (le_iSup A C))).le)
    (Opens.map_iSup i.base A).le
    (fun C C' h ↦ disjoint_iff.2 (congrArg (i ⁻¹ᵁ ·) (disjoint_iff.1 (hAdisj h)))) fun C ↦
      hgen _ _ (hAW C)
  have hchart (p : X) : ∃ V : X.Opens, p ∈ V ∧ V ≤ W p ∧
      (∀ y ∈ V, y ∉ ⨆ C, A C → y = p) ∧ IsAffineOpen ((⨆ C, A C) ⊓ V) := by
    by_cases hp : p ∈ ⨆ C, A C
    · obtain ⟨_, ⟨B, hB, rfl⟩, hpB, hBW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
        (show p ∈ (⨆ C, A C) ⊓ W p from ⟨hp, hW p⟩) (Opens.isOpen _)
      exact ⟨B, hpB, fun _ h ↦ (hBW h).2, fun y hy h ↦ (h (hBW hy).1).elim,
        (inf_eq_right.2 (show B ≤ ⨆ C, A C from fun _ h ↦ (hBW h).1)).symm ▸ hB⟩
    · exact hV p hp
  choose chart hmem hle hinf haff using hchart
  exact ⟨_, ⟨chart, hmem, fun p q hpq y hy ↦ by_contra fun h ↦
    hpq ((hinf p y hy.1 h).symm.trans (hinf q y hy.2 h)), fun p ↦ hgen _ p (hle p)⟩, g, haff⟩

/-! ### The lifting -/

/-- An invertible sheaf on a surjective closed subscheme `Z` of a scheme `X`, whose underlying space
is Noetherian of dimension at most one, is the pullback of an invertible sheaf on `X`. -/
theorem exists_modulePullback_iso_of_surjective (i : Z ⟶ X) [IsClosedImmersion i]
    (hsurj : Function.Surjective i) [NoetherianSpace X]
    (hdim : topologicalKrullDim X ≤ 1)
    (L : SheafOfModules.{u} (structureSheafRing Z.toRingedSpace))
    (hL : DCAG.SheafOfModules.IsInvertible Z.presheaf
      (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget₂ CommRingCat RingCat) Z.IsSheaf) L) :
    ∃ (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
      (_ : DCAG.SheafOfModules.IsInvertible X.presheaf
        (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget₂ CommRingCat RingCat) X.IsSheaf) M),
      Nonempty ((modulePullback i.toLRSHom.toShHom).obj M ≅ L) := by
  have hL' : IsInvertible Z.presheaf (structureSheafRing Z.toRingedSpace).property L := hL
  obtain ⟨V, C, g, haff⟩ :=
    exists_chartData_isAffineOpen_inf_of_topologicalKrullDim_le_one i hdim L
  choose unit hunit using fun p ↦ exists_appUnits_eq_of_surjective i hsurj (haff p)
    (generatorRatioUnit (X := Z.toRingedSpace) L (i ⁻¹ᵁ (V ⊓ C.chart p)) _ _)
  let D := C.liftedChartData g hunit
  exact ⟨D.descend, D.isInvertible_descend, ⟨D.pullbackIso⟩⟩

end DCAG.LiftInvertible
