/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NonvanishingTrivialize/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.LocallyFree
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic

/-!
# A section of an invertible module is a basis where it does not vanish

## Main definitions

* `DCAG.NonvanishingTrivialize.nonvanishingLocus`: the set of the points `x` with `s_x ∉ 𝔪_x L_x`,
  for a global section `s` of `L`.
* `DCAG.NonvanishingTrivialize.nonvanishingOpen`: the open set where a section of an invertible
  module does not vanish.

## Main results

* `DCAG.NonvanishingTrivialize.nonvanishingLocus_inter`: over `V`, the locus where `s` does not
  vanish is the basic open set of its function.
* `DCAG.NonvanishingTrivialize.isOpen_nonvanishingLocus`: the locus where a section of an invertible
  module does not vanish is open.
* `DCAG.NonvanishingTrivialize.bijective_smul`: a section is a basis of `L` over every open set
  where it does not vanish.
* `DCAG.NonvanishingTrivialize.isIso_over_of_le`: the morphism `𝒪_X ⟶ L` of `s` is an isomorphism
  over every open set where `s` does not vanish.
* `DCAG.NonvanishingTrivialize.isIso_over_nonvanishingOpen`: the morphism `𝒪_X ⟶ L` of `s` is an
  isomorphism over the open set where `s` does not vanish.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.SheafOfModules.TensorSheafification
open DCAG.SheafOfModules (IsInvertible)

universe u

namespace DCAG.NonvanishingTrivialize

/-! ### Sections and stalks of a module on a ringed space -/

section Stalk

variable (X : RingedSpace.{u}) (L : SheafOfModules.{u} (structureSheaf X.sheaf))

/-- The module structure of the sections of a sheaf of modules on a ringed space over the
sections of the structure sheaf, at the spelling `X.presheaf.obj (op U)` of the latter. This is
the ringed-space analogue of Mathlib's `Module Γ(X, U) Γ(M, U)` for a scheme. -/
noncomputable scoped instance moduleSections
    (P : PresheafOfModules.{u} (structureSheaf X.sheaf).obj) (U : Opens X) :
    Module (X.presheaf.obj (op U)) (P.obj (op U)) := (P.obj (op U)).isModule

/-- The `𝒪_{X,x}`-module structure on the stalk at `x` of the abelian presheaf underlying a
sheaf of modules on a ringed space. This is Mathlib's stalk-module instance, with the base
presheaf written as `X.presheaf`; it is the instance the statement of Stacks Tag 01CY names. -/
noncomputable scoped instance stalkModule (x : X) :
    Module (X.presheaf.stalk x) (TopCat.Presheaf.stalk (C := Ab.{u}) L.val.presheaf x) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) L.val x

variable {X L}

/-- The restriction of a section of a module to a smaller open set. -/
noncomputable def res {W W' : Opens X} (h : W' ⟶ W) (u : L.val.obj (op W)) : L.val.obj (op W') :=
  L.val.presheaf.map h.op u

/-- The germ of the restriction of a section is that of the section. -/
theorem germ_res {W W' : Opens X} (h : W' ⟶ W) (y : X) (hy : y ∈ W') (u : L.val.obj (op W)) :
    TopCat.Presheaf.germ L.val.presheaf W' y hy (res h u) =
      TopCat.Presheaf.germ L.val.presheaf W y (h.le hy) u :=
  TopCat.Presheaf.germ_res_apply L.val.presheaf h y hy u

/-- The restriction of the value of a global section is its value. -/
theorem res_eval (s : L.sections) {W W' : Opens X} (h : W' ⟶ W) :
    res h (s.eval (op W)) = s.eval (op W') :=
  s.property h.op

/-- Restriction is semilinear. -/
theorem res_smul {W W' : Opens X} (h : W' ⟶ W) (a : X.presheaf.obj (op W))
    (u : L.val.obj (op W)) : res h (a • u) = X.presheaf.map h.op a • res h u :=
  L.val.map_smul h.op a u

/-- The restriction of a multiple of a global section. -/
theorem res_smul_eval (s : L.sections) {W W' : Opens X} (h : W' ⟶ W)
    (a : X.presheaf.obj (op W)) :
    res h (a • s.eval (op W)) = X.presheaf.map h.op a • s.eval (op W') := by
  rw [res_smul, res_eval]

/-- The germ of `a • m` is the product of the germs. -/
theorem germ_smul (x : X) (U : Opens X) (hx : x ∈ U) (a : X.presheaf.obj (op U))
    (m : L.val.obj (op U)) :
    TopCat.Presheaf.germ L.val.presheaf U x hx (a • m) =
      X.presheaf.germ U x hx a • TopCat.Presheaf.germ L.val.presheaf U x hx m :=
  PresheafOfModules.germ_smul (R := X.presheaf) L.val x U hx a m

variable (X L)

/-- The submodule `𝔪_x M_x` of the stalk at `x`. -/
noncomputable def maximalSmul [∀ x : X, IsLocalRing (X.presheaf.stalk x)] (x : X) :
    Submodule (X.presheaf.stalk x) (TopCat.Presheaf.stalk (C := Ab.{u}) L.val.presheaf x) :=
  IsLocalRing.maximalIdeal (X.presheaf.stalk x) • ⊤

variable {X L}

/-- The product `r • m` lies in `𝔪_x M_x` if and only if `r` is not a unit or `m` lies in `𝔪_x M_x`.
-/
theorem smul_mem_maximalSmul_iff [∀ x : X, IsLocalRing (X.presheaf.stalk x)]
    {x : X} (r : X.presheaf.stalk x)
    (m : TopCat.Presheaf.stalk (C := Ab.{u}) L.val.presheaf x) :
    r • m ∈ maximalSmul X L x ↔ ¬ IsUnit r ∨ m ∈ maximalSmul X L x := by
  constructor
  · intro h
    by_cases hr : IsUnit r
    · exact Or.inr ((Submodule.smul_mem_iff_of_isUnit _ hr).mp h)
    · exact Or.inl hr
  · rintro (hr | hm)
    · exact Submodule.smul_mem_smul ((IsLocalRing.mem_maximalIdeal r).mpr hr) Submodule.mem_top
    · exact Submodule.smul_mem _ _ hm

end Stalk

/-! ### The sheaf conditions, at this file's spellings -/

section SheafCondition

variable {X : RingedSpace.{u}} {L : SheafOfModules.{u} (structureSheaf X.sheaf)}

/-- Two restrictions are the restriction to the smaller open set. -/
theorem res_res {W W' W'' : Opens X} (h : W' ⟶ W) (h' : W'' ⟶ W') (h'' : W'' ⟶ W)
    (u : L.val.obj (op W)) : res h' (res h u) = res h'' u := by
  change L.val.presheaf.map h'.op (L.val.presheaf.map h.op u) = L.val.presheaf.map h''.op u
  have e : L.val.presheaf.map h.op ≫ L.val.presheaf.map h'.op = L.val.presheaf.map h''.op :=
    (L.val.presheaf.map_comp h.op h'.op).symm
  exact (ConcreteCategory.comp_apply (L.val.presheaf.map h.op)
    (L.val.presheaf.map h'.op) u).symm.trans (ConcreteCategory.congr_hom e u)

/-- A section of `𝒪_X` is a unit on the open subsets of its basic open set. -/
theorem isUnit_res_of_le_basicOpen {U W : Opens X} (f : X.presheaf.obj (op U)) (h : W ⟶ U)
    (hW : W ≤ X.basicOpen f) : IsUnit (X.presheaf.map h.op f) := by
  refine X.isUnit_of_isUnit_germ W _ fun x hx ↦ ?_
  rw [TopCat.Presheaf.germ_res_apply]
  exact (X.mem_basicOpen f x (h.le hx)).mp (hW hx)

/-- Two sections of `𝒪_X` that agree on a covering are equal. -/
theorem eq_of_res_eq_ring {ι : Type u} (C : ι → Opens X) (W : Opens X) (iCW : ∀ i, C i ⟶ W)
    (hcover : W ≤ iSup C) (a b : X.presheaf.obj (op W))
    (h : ∀ i, X.presheaf.map (iCW i).op a = X.presheaf.map (iCW i).op b) : a = b :=
  TopCat.Sheaf.eq_of_locally_eq' X.sheaf C W iCW hcover a b h

/-- Two sections of a module that agree on a covering are equal. -/
theorem eq_of_res_eq {ι : Type u} (C : ι → Opens X) (W : Opens X) (iCW : ∀ i, C i ⟶ W)
    (hcover : W ≤ iSup C) (m m' : L.val.obj (op W))
    (h : ∀ i, res (iCW i) m = res (iCW i) m') : m = m' :=
  TopCat.Sheaf.eq_of_locally_eq' (⟨L.val.presheaf, L.isSheaf⟩ : TopCat.Sheaf Ab.{u} _) C W iCW
    hcover m m' h

/-- Compatible sections of `𝒪_X` on a covering are the restrictions of one section. -/
theorem exists_res_eq_ring {ι : Type u} (C : ι → Opens X) (W : Opens X) (iCW : ∀ i, C i ⟶ W)
    (hcover : W ≤ iSup C) (a : ∀ i, X.presheaf.obj (op (C i)))
    (hcompat : ∀ i j, X.presheaf.map (homOfLE (inf_le_left : C i ⊓ C j ≤ C i)).op (a i) =
      X.presheaf.map (homOfLE (inf_le_right : C i ⊓ C j ≤ C j)).op (a j)) :
    ∃ A : X.presheaf.obj (op W), ∀ i, X.presheaf.map (iCW i).op A = a i :=
  (TopCat.Sheaf.existsUnique_gluing' X.sheaf C W iCW hcover a hcompat).exists

end SheafCondition

/-! ### The trivializing map, at the ringed-space section spellings -/

section Triv

variable {X : RingedSpace.{u}} {L : SheafOfModules.{u} (structureSheaf X.sheaf)} {V : Opens X}
  (τ : DCAG.SheafDescent.Trivialization X.presheaf L.val V)

/-- The function of a section of `L` for a trivialization over `V`. -/
noncomputable def triv {W : Opens X} (h : W ⟶ V) (u : L.val.obj (op W)) :
    X.presheaf.obj (op W) := τ.θ W h u

/-- The map `triv` is injective. -/
theorem triv_injective {W : Opens X} (h : W ⟶ V) : Function.Injective (triv τ h) :=
  (τ.θ W h).injective

/-- The map `triv` commutes with restriction. -/
theorem triv_res {W W' : Opens X} (h : W ⟶ V) (h' : W' ⟶ W) (h'' : W' ⟶ V)
    (u : L.val.obj (op W)) :
    triv τ h'' (res h' u) = X.presheaf.map h'.op (triv τ h u) :=
  τ.θ_naturality h h' u

/-- The map `triv` is additive. -/
theorem triv_add {W : Opens X} (h : W ⟶ V) (u u' : L.val.obj (op W)) :
    triv τ h (u + u') = triv τ h u + triv τ h u' :=
  (τ.θ W h).toLinearMap.map_add u u'

/-- The map `triv` is linear. -/
theorem triv_smul {W : Opens X} (h : W ⟶ V) (a : X.presheaf.obj (op W))
    (u : L.val.obj (op W)) : triv τ h (a • u) = a * triv τ h u :=
  (τ.θ W h).toLinearMap.map_smul a u

/-- The section of `L` over `V` that the trivialization sends to `1`. -/
noncomputable def basis : L.val.obj (op V) := τ.basis

/-- The function of `basis` is `1`. -/
theorem triv_basis : triv τ (𝟙 V) (basis τ) = 1 := τ.θ_basis

/-- The function of the restriction of `basis` is `1`. -/
theorem triv_res_basis {W : Opens X} (h : W ⟶ V) : triv τ h (res h (basis τ)) = 1 :=
  τ.θ_basisAt h

/-- Every section of `L` over `V` is the product of its function with `basis`. -/
theorem eq_triv_smul_basis (u : L.val.obj (op V)) : u = triv τ (𝟙 V) u • basis τ :=
  triv_injective τ (𝟙 V) (by rw [triv_smul, triv_basis, mul_one])

end Triv

/-! ### The nonvanishing locus -/

section Locus

variable (X : RingedSpace.{u}) (L : SheafOfModules.{u} (structureSheaf X.sheaf))
  [∀ x : X, IsLocalRing (X.presheaf.stalk x)]

/-- The set of the points `x` with `s_x ∉ 𝔪_x L_x`, for a global section `s` of `L`. -/
noncomputable def nonvanishingLocus (s : L.sections) : Set X :=
  {x | (TopCat.Presheaf.Γgerm L.val.presheaf x).hom (s.eval (op ⊤)) ∉ maximalSmul X L x}

/-- The definition of `nonvanishingLocus`. -/
theorem mem_nonvanishingLocus_iff (s : L.sections) (x : X) :
    x ∈ nonvanishingLocus X L s ↔
      TopCat.Presheaf.Γgerm L.val.presheaf x (s.eval (op ⊤)) ∉ maximalSmul X L x :=
  Iff.rfl

variable {X L} {V : Opens X}
  (τ : DCAG.SheafDescent.Trivialization X.presheaf L.val V)

/-- An element of the stalk is the germ of a section with function in the maximal ideal. -/
def TrivGermMem (y : X) (m : TopCat.Presheaf.stalk (C := Ab.{u}) L.val.presheaf y) : Prop :=
  ∃ (W : Opens X) (hyW : y ∈ W) (h : W ⟶ V) (u : L.val.obj (op W)),
    TopCat.Presheaf.germ L.val.presheaf W y hyW u = m ∧
      X.presheaf.germ W y hyW (triv τ h u) ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y)

/-- The property `TrivGermMem` holds for sums. -/
theorem trivGermMem_add {y : X} {m m' : TopCat.Presheaf.stalk (C := Ab.{u}) L.val.presheaf y}
    (hm : TrivGermMem τ y m) (hm' : TrivGermMem τ y m') : TrivGermMem τ y (m + m') := by
  obtain ⟨W, hyW, h, u, hu, hmem⟩ := hm
  obtain ⟨W', hyW', h', u', hu', hmem'⟩ := hm'
  have hiW : W ⊓ W' ⟶ W := homOfLE inf_le_left
  have hiW' : W ⊓ W' ⟶ W' := homOfLE inf_le_right
  have hyI : y ∈ W ⊓ W' := ⟨hyW, hyW'⟩
  refine ⟨W ⊓ W', hyI, hiW ≫ h, res hiW u + res hiW' u', ?_, ?_⟩
  · have hadd : TopCat.Presheaf.germ L.val.presheaf (W ⊓ W') y hyI (res hiW u + res hiW' u') =
        TopCat.Presheaf.germ L.val.presheaf (W ⊓ W') y hyI (res hiW u) +
          TopCat.Presheaf.germ L.val.presheaf (W ⊓ W') y hyI (res hiW' u') :=
      map_add _ _ _
    rw [hadd, germ_res, germ_res, hu, hu']
  · have e : triv τ (hiW ≫ h) (res hiW u + res hiW' u') =
        X.presheaf.map hiW.op (triv τ h u) + X.presheaf.map hiW'.op (triv τ h' u') := by
      rw [triv_add, triv_res τ h hiW (hiW ≫ h) u, triv_res τ h' hiW' (hiW ≫ h) u']
    rw [e, map_add, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
    exact add_mem hmem hmem'

/-- The property `TrivGermMem` holds for multiples by elements of the maximal ideal. -/
theorem trivGermMem_smul {y : X} (hy : y ∈ V) {r : X.presheaf.stalk y}
    (hr : r ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y))
    (m : TopCat.Presheaf.stalk (C := Ab.{u}) L.val.presheaf y) : TrivGermMem τ y (r • m) := by
  obtain ⟨W, hWV, hyW, u, hu⟩ := TopCat.Presheaf.exists_le_germ_eq L.val.presheaf m hy
  obtain ⟨W', hW'W, hyW', a, ha⟩ := TopCat.Presheaf.exists_le_germ_eq X.presheaf r hyW
  have hiW' : W' ⟶ W := homOfLE hW'W
  refine ⟨W', hyW', hiW' ≫ homOfLE hWV, a • res hiW' u, ?_, ?_⟩
  · rw [germ_smul, germ_res hiW' y hyW' u, ha, hu]
  · rw [triv_smul, map_mul, ha]
    exact Ideal.mul_mem_right _ _ hr

/-- The germs of `basis` do not lie in `𝔪_y L_y`. -/
theorem notMem_maximalSmul_germ_basis {y : X} (hy : y ∈ V) :
    TopCat.Presheaf.germ L.val.presheaf V y hy (basis τ) ∉ maximalSmul X L y := by
  intro hmem
  have hmem' : TopCat.Presheaf.germ L.val.presheaf V y hy (basis τ) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk y) •
        (⊤ : Submodule (X.presheaf.stalk y)
          (TopCat.Presheaf.stalk (C := Ab.{u}) L.val.presheaf y)) := hmem
  obtain ⟨W, hyW, h, u, hu, hmaxl⟩ :=
    Submodule.smul_induction_on (p := TrivGermMem τ y) hmem'
      (fun _ hr m _ ↦ trivGermMem_smul τ hy hr m)
      fun _ _ hm hm' ↦ trivGermMem_add τ hm hm'
  obtain ⟨W', hyW', iW, iV, heq⟩ :=
    TopCat.Presheaf.germ_eq L.val.presheaf y hyW hy u (basis τ) hu
  have h3 : X.presheaf.map iW.op (triv τ h u) = 1 := by
    rw [← triv_res τ h iW (iW ≫ h) u, show res iW u = res iV (basis τ) from heq]
    exact triv_res_basis τ iV
  rw [← TopCat.Presheaf.germ_res_apply X.presheaf iW y hyW', h3, map_one] at hmaxl
  exact IsLocalRing.notMem_maximalIdeal.mpr isUnit_one hmaxl

/-- The function of a global section over `V`. -/
noncomputable def trivEval (s : L.sections) : X.presheaf.obj (op V) :=
  triv τ (𝟙 V) (s.eval (op V))

omit [∀ x : X, IsLocalRing (X.presheaf.stalk x)] in
/-- The restriction of `trivEval` is the function of the restriction. -/
theorem res_trivEval (s : L.sections) {W : Opens X} (h : W ⟶ V) :
    X.presheaf.map h.op (trivEval τ s) = triv τ h (s.eval (op W)) := by
  rw [trivEval, ← triv_res τ (𝟙 V) h h (s.eval (op V)), res_eval]

/-- A section does not vanish at `y` if and only if the germ of its function is a unit. -/
theorem mem_nonvanishingLocus_iff_isUnit (s : L.sections) {y : X} (hy : y ∈ V) :
    y ∈ nonvanishingLocus X L s ↔ IsUnit (X.presheaf.germ V y hy (trivEval τ s)) := by
  have hsV : s.eval (op V) = trivEval τ s • basis τ := eq_triv_smul_basis τ _
  have hres : L.val.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (s.eval (op ⊤)) = s.eval (op V) :=
    res_eval s (homOfLE (le_top : V ≤ ⊤))
  have hg : TopCat.Presheaf.Γgerm L.val.presheaf y (s.eval (op ⊤)) =
      X.presheaf.germ V y hy (trivEval τ s) •
        TopCat.Presheaf.germ L.val.presheaf V y hy (basis τ) := by
    rw [← TopCat.Presheaf.Γgerm_res_apply (i := homOfLE (le_top : V ≤ ⊤)) L.val.presheaf y hy
      (s.eval (op ⊤)), hres, hsV, germ_smul]
  rw [mem_nonvanishingLocus_iff, hg, smul_mem_maximalSmul_iff, not_or, not_not]
  exact and_iff_left (notMem_maximalSmul_germ_basis τ hy)

/-- Over `V`, the locus where `s` does not vanish is the basic open set of its function. -/
theorem nonvanishingLocus_inter (s : L.sections) :
    nonvanishingLocus X L s ∩ (V : Set X) = (X.basicOpen (trivEval τ s) : Set X) := by
  ext y
  constructor
  · rintro ⟨hys, hyV⟩
    exact (X.mem_basicOpen _ y hyV).mpr ((mem_nonvanishingLocus_iff_isUnit τ s hyV).mp hys)
  · intro hy
    have hyV : y ∈ V := X.basicOpen_le _ hy
    exact ⟨(mem_nonvanishingLocus_iff_isUnit τ s hyV).mpr ((X.mem_basicOpen _ y hyV).mp hy), hyV⟩

end Locus

/-! ### Openness of the nonvanishing locus -/

section Openness

variable (X : RingedSpace.{u}) (L : SheafOfModules.{u} (structureSheaf X.sheaf))
  [∀ x : X, IsLocalRing (X.presheaf.stalk x)]
  [IsInvertible X.sheaf.obj (structureSheaf X.sheaf).property L]

/-- An invertible module on a space whose stalks are local rings has trivializations over a
covering. -/
theorem exists_cover_trivialization :
    ∃ V : X → Opens X, iSup V = ⊤ ∧
      ∀ x : X, Nonempty (DCAG.SheafDescent.Trivialization X.presheaf L.val (V x)) := by
  have h' : IsInvertible X.presheaf (structureSheaf X.sheaf).property L := ‹_›
  exact DCAG.SheafRankOne.exists_cover_trivialization_of_isInvertible
    (X := X) (structureSheaf X.sheaf).property L

/-- A point where `s` does not vanish lies in the basic open set of its function for a
trivialization. -/
private theorem exists_trivialization_mem_basicOpen (s : L.sections) {y : X}
    (hy : y ∈ nonvanishingLocus X L s) :
    ∃ (V : Opens X) (τ : DCAG.SheafDescent.Trivialization X.presheaf L.val V),
      y ∈ X.basicOpen (trivEval τ s) := by
  obtain ⟨V, hV, htriv⟩ := exists_cover_trivialization X L
  obtain ⟨z, hz⟩ : ∃ z : X, y ∈ V z := Opens.mem_iSup.mp (hV ▸ Opens.mem_top y)
  obtain ⟨τ⟩ := htriv z
  exact ⟨V z, τ, (X.mem_basicOpen _ y hz).mpr ((mem_nonvanishingLocus_iff_isUnit τ s hz).mp hy)⟩

/-- The locus where a section of an invertible module does not vanish is open. -/
@[ega "0 5.5.2" "openness of X_f"]
theorem isOpen_nonvanishingLocus (s : L.sections) : IsOpen (nonvanishingLocus X L s) := by
  refine isOpen_iff_forall_mem_open.mpr fun y hy ↦ ?_
  obtain ⟨V, τ, hyB⟩ := exists_trivialization_mem_basicOpen X L s hy
  exact ⟨_, (nonvanishingLocus_inter τ s).symm.subset.trans Set.inter_subset_left,
    (X.basicOpen _).2, hyB⟩

/-- The open set where a section of an invertible module does not vanish. -/
noncomputable def nonvanishingOpen (s : L.sections) : Opens X :=
  ⟨nonvanishingLocus X L s, isOpen_nonvanishingLocus X L s⟩

/-- The set of points of `nonvanishingOpen` is `nonvanishingLocus`. -/
@[simp] theorem coe_nonvanishingOpen (s : L.sections) :
    (nonvanishingOpen X L s : Set X) = nonvanishingLocus X L s := rfl

end Openness

/-! ### Multiplication by a nonvanishing section is bijective -/

section Bijective

variable {X : RingedSpace.{u}} {L : SheafOfModules.{u} (structureSheaf X.sheaf)}
  [∀ x : X, IsLocalRing (X.presheaf.stalk x)]

omit [∀ x : X, IsLocalRing (X.presheaf.stalk x)] in
/-- If the function of `s` is a unit over `W`, then `s` is a basis of `L` over `W`. -/
theorem bijective_smul_of_isUnit {V : Opens X}
    (τ : DCAG.SheafDescent.Trivialization X.presheaf L.val V) (s : L.sections)
    {W : Opens X} (h : W ⟶ V) (hu : IsUnit (triv τ h (s.eval (op W)))) :
    Function.Bijective fun a : X.presheaf.obj (op W) ↦ a • s.eval (op W) := by
  obtain ⟨v, hv⟩ := hu
  refine ⟨fun a b hab ↦ (Units.mul_left_inj v).mp ?_,
    fun l ↦ ⟨triv τ h l * (↑v⁻¹ : X.presheaf.obj (op W)), triv_injective τ h ?_⟩⟩
  · rw [hv, ← triv_smul, ← triv_smul]
    exact congrArg (triv τ h) hab
  · rw [triv_smul, ← hv, mul_assoc, Units.inv_mul, mul_one]

omit [∀ x : X, IsLocalRing (X.presheaf.stalk x)] in
/-- If `a ↦ a • s` is injective over the members of a covering of `W`, then it is injective over
`W`. -/
theorem injective_smul_of_cover {ι : Type u} (s : L.sections) (C : ι → Opens X) (W : Opens X)
    (iCW : ∀ i, C i ⟶ W) (hcover : W ≤ iSup C)
    (hC : ∀ i, Function.Injective fun a : X.presheaf.obj (op (C i)) ↦ a • s.eval (op (C i))) :
    Function.Injective fun a : X.presheaf.obj (op W) ↦ a • s.eval (op W) := by
  intro a b hab
  refine eq_of_res_eq_ring C W iCW hcover a b fun i ↦ hC i ?_
  change X.presheaf.map (iCW i).op a • s.eval (op (C i)) =
    X.presheaf.map (iCW i).op b • s.eval (op (C i))
  rw [← res_smul_eval s (iCW i) a, ← res_smul_eval s (iCW i) b]
  exact congrArg (res (iCW i)) hab

omit [∀ x : X, IsLocalRing (X.presheaf.stalk x)] in
/-- If `a ↦ a • s` is bijective over the open subsets of the members of a covering of `W`, then it
is surjective over `W`. -/
theorem surjective_smul_of_cover {ι : Type u} (s : L.sections) (C : ι → Opens X) (W : Opens X)
    (iCW : ∀ i, C i ⟶ W) (hcover : W ≤ iSup C)
    (hC : ∀ i (W' : Opens X), W' ≤ C i →
      Function.Bijective fun a : X.presheaf.obj (op W') ↦ a • s.eval (op W')) :
    Function.Surjective fun a : X.presheaf.obj (op W) ↦ a • s.eval (op W) := by
  intro l
  choose a ha using fun i ↦ (hC i (C i) le_rfl).2 (res (iCW i) l)
  have ha' : ∀ i, a i • s.eval (op (C i)) = res (iCW i) l := ha
  have hcompat : ∀ i j,
      X.presheaf.map (homOfLE (inf_le_left : C i ⊓ C j ≤ C i)).op (a i) =
        X.presheaf.map (homOfLE (inf_le_right : C i ⊓ C j ≤ C j)).op (a j) := by
    intro i j
    have hiW : C i ⊓ C j ⟶ W := homOfLE ((inf_le_left : C i ⊓ C j ≤ C i).trans (leOfHom (iCW i)))
    refine (hC i (C i ⊓ C j) inf_le_left).1 ?_
    change X.presheaf.map (homOfLE (inf_le_left : C i ⊓ C j ≤ C i)).op (a i) •
        s.eval (op (C i ⊓ C j)) =
      X.presheaf.map (homOfLE (inf_le_right : C i ⊓ C j ≤ C j)).op (a j) •
        s.eval (op (C i ⊓ C j))
    rw [← res_smul_eval s (homOfLE (inf_le_left : C i ⊓ C j ≤ C i)) (a i),
      ← res_smul_eval s (homOfLE (inf_le_right : C i ⊓ C j ≤ C j)) (a j), ha' i, ha' j,
      res_res (iCW i) (homOfLE (inf_le_left : C i ⊓ C j ≤ C i)) hiW l,
      res_res (iCW j) (homOfLE (inf_le_right : C i ⊓ C j ≤ C j)) hiW l]
  obtain ⟨A, hA⟩ := exists_res_eq_ring C W iCW hcover a hcompat
  refine ⟨A, eq_of_res_eq C W iCW hcover _ l fun i ↦ ?_⟩
  change res (iCW i) (A • s.eval (op W)) = res (iCW i) l
  rw [res_smul_eval, hA i, ha' i]

variable [IsInvertible X.sheaf.obj (structureSheaf X.sheaf).property L]

/-- Near a point where `s` does not vanish, `s` is a basis of `L` over every open set. -/
theorem exists_nhd_bijective_smul (s : L.sections) {y : X} (hy : y ∈ nonvanishingLocus X L s) :
    ∃ G : Opens X, y ∈ G ∧ ∀ W' : Opens X, W' ≤ G →
      Function.Bijective fun a : X.presheaf.obj (op W') ↦ a • s.eval (op W') := by
  obtain ⟨V, τ, hyB⟩ := exists_trivialization_mem_basicOpen X L s hy
  refine ⟨X.basicOpen (trivEval τ s), hyB, fun W' hW' ↦ ?_⟩
  have hle : W' ≤ V := hW'.trans (X.basicOpen_le _)
  refine bijective_smul_of_isUnit τ s (homOfLE hle) ?_
  rw [← res_trivEval τ s (homOfLE hle)]
  exact isUnit_res_of_le_basicOpen (trivEval τ s) (homOfLE hle) hW'

/-- A section is a basis of `L` over every open set where it does not vanish. -/
theorem bijective_smul (s : L.sections) {W : Opens X}
    (hW : W ≤ nonvanishingOpen X L s) :
    Function.Bijective fun a : X.presheaf.obj (op W) ↦ a • s.eval (op W) := by
  choose G hyG hGbij using fun y : W ↦ exists_nhd_bijective_smul s (hW y.2)
  let C : W → Opens X := fun y ↦ W ⊓ G y
  have hCle : ∀ y : W, C y ⟶ W := fun _ ↦ homOfLE inf_le_left
  have hcover : W ≤ iSup C := fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hx, hyG ⟨x, hx⟩⟩
  have hCbij : ∀ (y : W) (W' : Opens X), W' ≤ C y →
      Function.Bijective fun a : X.presheaf.obj (op W') ↦ a • s.eval (op W') :=
    fun y W' h ↦ hGbij y W' (h.trans inf_le_right)
  exact ⟨injective_smul_of_cover s C W hCle hcover fun y ↦ (hCbij y _ le_rfl).1,
    surjective_smul_of_cover s C W hCle hcover hCbij⟩

end Bijective

/-! ### Multiplication by a section -/

section Multiplication

variable {X : RingedSpace.{u}} {L : SheafOfModules.{u} (structureSheaf X.sheaf)}

/-- The morphism `𝒪_X ⟶ L` of a global section `s` is `a ↦ a • s`. -/
theorem unitHomEquiv_symm_app (s : L.sections) (W : Opens X) (a : X.presheaf.obj (op W)) :
    (L.unitHomEquiv.symm s).val.app (op W) a = a • s.eval (op W) := by
  have h1 : s.eval (op W) = (L.unitHomEquiv.symm s).val.app (op W)
      (1 : X.presheaf.obj (op W)) := by
    conv_lhs => rw [← L.unitHomEquiv.apply_symm_apply s]
    exact SheafOfModules.unitHomEquiv_apply_coe L _ (op W)
  have h2 : ((L.unitHomEquiv.symm s).val.app (op W)).hom
      (a • (1 : X.presheaf.obj (op W))) =
      a • ((L.unitHomEquiv.symm s).val.app (op W)).hom (1 : X.presheaf.obj (op W)) :=
    map_smul _ a _
  rw [h1, ← h2, smul_eq_mul, mul_one]

end Multiplication

/-! ### The trivialization on the nonvanishing open -/

section Trivialization

variable {X : RingedSpace.{u}} {L : SheafOfModules.{u} (structureSheaf X.sheaf)}

/-- A morphism of modules that is bijective on sections over `W` is an isomorphism of groups there.
-/
theorem isIso_toPresheaf_app_of_bijective {M N : SheafOfModules.{u} (structureSheaf X.sheaf)}
    (φ : M ⟶ N) (W : Opens X)
    (h : Function.Bijective fun m : M.val.obj (op W) ↦ φ.val.app (op W) m) :
    IsIso (((PresheafOfModules.toPresheaf (structureSheaf X.sheaf).obj).map
      ((SheafOfModules.forget (structureSheaf X.sheaf)).map φ)).app (op W)) := by
  rwa [← isIso_iff_of_reflects_iso _ (forget Ab.{u}), isIso_iff_bijective]

variable [∀ x : X, IsLocalRing (X.presheaf.stalk x)]
  [IsInvertible X.sheaf.obj (structureSheaf X.sheaf).property L]

/-- The morphism `𝒪_X ⟶ L` of `s` is an isomorphism over every open set where `s` does not vanish.
-/
theorem isIso_over_of_le (s : L.sections) {U : Opens X} (hU : U ≤ nonvanishingOpen X L s) :
    IsIso ((L.unitHomEquiv.symm s).over U) := by
  have happ : ∀ Y : (Over U)ᵒᵖ, IsIso (((PresheafOfModules.toPresheaf
      ((structureSheaf X.sheaf).over U).obj).map ((SheafOfModules.forget
        ((structureSheaf X.sheaf).over U)).map ((L.unitHomEquiv.symm s).over U))).app Y) := by
    intro Y
    change IsIso (((PresheafOfModules.toPresheaf (structureSheaf X.sheaf).obj).map
      ((SheafOfModules.forget (structureSheaf X.sheaf)).map (L.unitHomEquiv.symm s))).app
        (op (unop Y).left))
    refine isIso_toPresheaf_app_of_bijective _ _ ?_
    have hfun : (fun m : (SheafOfModules.unit (structureSheaf X.sheaf)).val.obj
        (op (unop Y).left) => (L.unitHomEquiv.symm s).val.app (op (unop Y).left) m) =
        fun a : X.presheaf.obj (op (unop Y).left) ↦ a • s.eval (op (unop Y).left) :=
      funext fun a ↦ unitHomEquiv_symm_app s (unop Y).left a
    rw [hfun]
    exact bijective_smul s ((leOfHom (unop Y).hom).trans hU)
  have h2 : IsIso ((PresheafOfModules.toPresheaf ((structureSheaf X.sheaf).over U).obj).map
      ((SheafOfModules.forget ((structureSheaf X.sheaf).over U)).map
        ((L.unitHomEquiv.symm s).over U))) := NatIso.isIso_of_isIso_app _
  have h3 : IsIso ((SheafOfModules.forget ((structureSheaf X.sheaf).over U)).map
      ((L.unitHomEquiv.symm s).over U)) :=
    isIso_of_reflects_iso _ (PresheafOfModules.toPresheaf ((structureSheaf X.sheaf).over U).obj)
  exact isIso_of_reflects_iso _ (SheafOfModules.forget ((structureSheaf X.sheaf).over U))

/-- The morphism `𝒪_X ⟶ L` of `s` is an isomorphism over the open set where `s` does not vanish. -/
@[ega "0 5.5.4" "rank 1 case", ega "0 5.5.2" "(b) => (a)"]
instance isIso_over_nonvanishingOpen (s : L.sections) :
    IsIso ((L.unitHomEquiv.symm s).over (nonvanishingOpen X L s)) :=
  isIso_over_of_le s le_rfl

end Trivialization

end DCAG.NonvanishingTrivialize

end
