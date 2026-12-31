/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/IdealSheafSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SheavesOfModules.Divisors.IdealSheafSections.DualBasisOne
public import SchemeTheory.Divisors.EffectiveCartierCriterion
public import SchemeTheory.Divisors.IdealSheafSections.KernelSections
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sections of the ideal sheaf of a closed subscheme

The ideal sheaf of a closed subscheme `D` of `X` is the kernel of `𝒪_X ⟶ i_* 𝒪_D`.

## Main definitions

* `DCAG.Divisors.subschemeStructureHom`: the map `𝒪_X ⟶ i_* 𝒪_D`.
* `DCAG.Divisors.idealSheafSection`: a section of the ideal sheaf as a section of the structure
  sheaf.
* `DCAG.Divisors.dualBasisOneOfPrincipal`: the dual basis of the ideal sheaf over an affine open
  where a nonzerodivisor generates the ideal.

## Main results

* `DCAG.Divisors.subschemeι_app_eq_zero_iff_exists_idealSheafSection`: the sections of the ideal
  sheaf are those that vanish on `D`.
* `DCAG.Divisors.mem_ideal_iff_exists_idealSheafSection`: over an affine open they form the ideal
  of `D`.
* `DCAG.Divisors.mem_nonZeroDivisors_res`: the restriction of a nonzerodivisor from an affine open
  is a nonzerodivisor.
* `DCAG.Divisors.isEffectiveCartierDivisor_of_forall_mem_support`: a closed subscheme is an
  effective Cartier divisor if a nonzerodivisor generates its ideal on an affine open around each
  point of its support.

## References

* [Stacks Project, Tag 01WS](https://stacks.math.columbia.edu/tag/01WS)
* [Stacks Project, Tag 01WR](https://stacks.math.columbia.edu/tag/01WR)
* [Stacks Project, Tag 01C2](https://stacks.math.columbia.edu/tag/01C2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.Divisors

variable {X : Scheme.{u}}

/-! ### Restriction and gluing of sections of the structure sheaf -/

/-- Restricting a section of the structure sheaf twice is restricting it once. -/
lemma res_res {U V W : X.Opens} (h₁ : W ≤ V) (h₂ : V ≤ U) (f : Γ(X, U)) :
    X.presheaf.map (homOfLE h₁).op (X.presheaf.map (homOfLE h₂).op f) =
      X.presheaf.map (homOfLE (h₁.trans h₂)).op f := by
  exact (ConcreteCategory.congr_hom (X.presheaf.map_comp (homOfLE h₂).op (homOfLE h₁).op) f).symm

/-- Two sections of the structure sheaf that agree on a cover are equal. -/
lemma eq_of_locally_eq {ι : Type*} (V : ι → X.Opens) (W : X.Opens) (iVW : ∀ i, V i ⟶ W)
    (hcover : W ≤ iSup V) (s t : Γ(X, W))
    (h : ∀ i, X.presheaf.map (iVW i).op s = X.presheaf.map (iVW i).op t) : s = t :=
  TopCat.Sheaf.eq_of_locally_eq' X.sheaf V W iVW hcover s t h

/-- A compatible family of sections of the structure sheaf on a cover glues uniquely. -/
lemma existsUnique_gluing {ι : Type*} (V : ι → X.Opens) (W : X.Opens) (iVW : ∀ i, V i ⟶ W)
    (hcover : W ≤ iSup V) (sf : ∀ i, Γ(X, V i))
    (h : TopCat.Presheaf.IsCompatible X.presheaf V sf) :
    ∃! s : Γ(X, W), ∀ i, X.presheaf.map (iVW i).op s = sf i :=
  TopCat.Sheaf.existsUnique_gluing' X.sheaf V W iVW hcover sf h

/-! ### Nonzerodivisors restrict to nonzerodivisors -/

/-- A nonzerodivisor on an affine open restricts to a nonzerodivisor on a basic open: the
restriction is a localization, hence flat. -/
lemma mem_nonZeroDivisors_res_basicOpen {U : X.Opens} (hU : IsAffineOpen U) {f : Γ(X, U)}
    (hf : f ∈ nonZeroDivisors Γ(X, U)) (g : Γ(X, U)) :
    X.presheaf.map (homOfLE (X.basicOpen_le g)).op f ∈ nonZeroDivisors Γ(X, X.basicOpen g) := by
  have := hU.isLocalization_basicOpen g
  exact IsLocalization.nonZeroDivisors_le_comap
    (M := Submonoid.powers g) (S := Γ(X, X.basicOpen g)) hf

/-- An open subset `W` of an affine open `U` is covered by basic opens of `U` contained in `W`. -/
private lemma exists_basicOpen_cover {U : X.Opens} (hU : IsAffineOpen U) {W : X.Opens}
    (hWU : W ≤ U) :
    ∃ g : W → Γ(X, U), (∀ x, X.basicOpen (g x) ≤ W) ∧ W ≤ iSup fun x ↦ X.basicOpen (g x) := by
  choose g hg hgmem using fun x : W ↦ hU.exists_basicOpen_le (V := W) x (hWU x.2)
  exact ⟨g, hg, fun y hy ↦ Opens.mem_iSup.2 ⟨⟨y, hy⟩, hgmem ⟨y, hy⟩⟩⟩

/-- A nonzerodivisor on an affine open restricts to a nonzerodivisor on every open subset. -/
lemma mem_nonZeroDivisors_res {U : X.Opens} (hU : IsAffineOpen U) {f : Γ(X, U)}
    (hf : f ∈ nonZeroDivisors Γ(X, U)) {W : X.Opens} (hWU : W ≤ U) :
    X.presheaf.map (homOfLE hWU).op f ∈ nonZeroDivisors Γ(X, W) := by
  have key : ∀ r : Γ(X, W), r * X.presheaf.map (homOfLE hWU).op f = 0 → r = 0 := by
    intro r hr
    obtain ⟨g, hg, hcover⟩ := exists_basicOpen_cover hU hWU
    refine eq_of_locally_eq (fun x : W ↦ X.basicOpen (g x)) W (fun x ↦ homOfLE (hg x))
      hcover r 0 fun x ↦ ?_
    rw [map_zero]
    refine (mul_right_mem_nonZeroDivisors_eq_zero_iff
      (mem_nonZeroDivisors_res_basicOpen hU hf (g x))).1 ?_
    rw [← res_res (hg x) hWU f, ← map_mul, hr, map_zero]
  exact mem_nonZeroDivisors_iff.2 ⟨fun r hr ↦ key r (by rw [mul_comm]; exact hr), key⟩

/-! ### The ideal cut out on an open subset of an affine open -/

/-- Restricting a section annihilated by the closed immersion keeps it annihilated. -/
lemma subschemeι_app_eq_zero_of_le (I : X.IdealSheafData) {W W' : X.Opens} (h : W' ≤ W)
    {r : Γ(X, W)} (hr : I.subschemeι.app W r = 0) :
    I.subschemeι.app W' (X.presheaf.map (homOfLE h).op r) = 0 := by
  have hnat := ConcreteCategory.congr_hom (I.subschemeι.naturality (homOfLE h).op) r
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply, hr, map_zero] at hnat
  exact hnat

/-- On an affine open `V` contained in an affine open `U` on which the ideal is generated by `f`, a
section annihilated by the closed immersion is a multiple of `f|_V`. -/
lemma exists_mul_of_subschemeι_app_eq_zero_affine (I : X.IdealSheafData) {U V : X.affineOpens}
    (hVU : V ≤ U) {f : Γ(X, (U : X.Opens))} (hf : I.ideal U = Ideal.span {f})
    (r : Γ(X, (V : X.Opens))) (hr : I.subschemeι.app (V : X.Opens) r = 0) :
    ∃ c : Γ(X, (V : X.Opens)), r = c * X.presheaf.map (homOfLE hVU).op f := by
  have h : r ∈ I.ideal V := by
    rw [← I.ker_subschemeι_app V]
    exact hr
  rw [← I.map_ideal hVU, hf, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton'] at h
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.symm⟩

/-- On an open subset of an affine open on which the ideal is generated by a nonzerodivisor `f`,
every section annihilated by the closed immersion is a multiple of `f`. -/
lemma exists_mul_of_subschemeι_app_eq_zero (I : X.IdealSheafData) (U : X.affineOpens)
    {f : Γ(X, (U : X.Opens))} (hf : I.ideal U = Ideal.span {f})
    (hfnzd : f ∈ nonZeroDivisors Γ(X, (U : X.Opens)))
    {W : X.Opens} (hWU : W ≤ (U : X.Opens)) (r : Γ(X, W))
    (hr : I.subschemeι.app W r = 0) :
    ∃ c : Γ(X, W), r = c * X.presheaf.map (homOfLE hWU).op f := by
  obtain ⟨g, hg, hcover⟩ := exists_basicOpen_cover U.2 hWU
  set V : W → X.Opens := fun x ↦ X.basicOpen (g x)
  have hVU : ∀ x, V x ≤ (U : X.Opens) := fun x ↦ (hg x).trans hWU
  have hdiv : ∀ x : W, ∃ c : Γ(X, V x),
      X.presheaf.map (homOfLE (hg x)).op r = c * X.presheaf.map (homOfLE (hVU x)).op f :=
    fun x ↦ exists_mul_of_subschemeι_app_eq_zero_affine I (V := X.affineBasicOpen (g x))
      (X.affineBasicOpen_le (g x)) hf _ (subschemeι_app_eq_zero_of_le I (hg x) hr)
  choose c hc using hdiv
  have key : ∀ (x : W) (A : X.Opens) (i : A ⟶ V x),
      X.presheaf.map i.op (c x) * X.presheaf.map (homOfLE (i.le.trans (hVU x))).op f =
        X.presheaf.map (homOfLE (i.le.trans (hg x))).op r := by
    intro x A i
    have h : X.presheaf.map i.op = X.presheaf.map (homOfLE i.le).op := rfl
    rw [h, ← res_res i.le (hg x) r, hc x, map_mul, res_res]
  have hcompat : TopCat.Presheaf.IsCompatible X.presheaf V c := by
    intro x y
    rw [← sub_eq_zero]
    refine (mul_right_mem_nonZeroDivisors_eq_zero_iff
      (mem_nonZeroDivisors_res U.2 hfnzd
        ((Opens.infLELeft (V x) (V y)).le.trans (hVU x)))).1 ?_
    rw [sub_mul, key x _ (Opens.infLELeft (V x) (V y)),
      key y _ (Opens.infLERight (V x) (V y))]
    exact sub_eq_zero.2 rfl
  obtain ⟨cc, hcc, -⟩ := existsUnique_gluing V W (fun x ↦ homOfLE (hg x)) hcover c hcompat
  refine ⟨cc, eq_of_locally_eq V W (fun x ↦ homOfLE (hg x)) hcover _ _ fun x ↦ ?_⟩
  rw [map_mul, res_res, hcc x]
  exact hc x

/-! ### Sections of the ideal sheaf -/

/-- The map `𝒪_X ⟶ i_* 𝒪_D` of the closed immersion cutting out the closed subscheme `I`, as a
morphism of sheaves of `𝒪_X`-modules. The ideal sheaf `DCAG.Divisors.idealSheafOfModules` is
its kernel, by definition. -/
abbrev subschemeStructureHom (I : X.IdealSheafData) :
    SheafOfModules.unit (structureSheafRing X.toRingedSpace) ⟶
      (SheafOfModules.pushforward
        (structureSheafHom I.subschemeι.toLRSHom.toShHom)).obj
        (SheafOfModules.unit (structureSheafRing I.subscheme.toRingedSpace)) :=
  SheafOfModules.unitToPushforwardObjUnit (structureSheafHom I.subschemeι.toLRSHom.toShHom)

/-- A section of the ideal sheaf as a section of the structure sheaf: the inclusion `ℐ_D ⟶ 𝒪_X` on
sections over an open set. -/
def idealSheafSection (I : X.IdealSheafData) {V : X.Opens}
    (y : (idealSheafOfModules I).val.obj (op V)) : Γ(X, V) :=
  (kernel.ι (subschemeStructureHom I)).val.app (op V) y

/-- The inclusion of the ideal sheaf is injective on sections. -/
lemma idealSheafSection_injective (I : X.IdealSheafData) {V : X.Opens} :
    Function.Injective (idealSheafSection I (V := V)) :=
  DCAG.SheafOfModules.injective_kernel_ι_app (subschemeStructureHom I) (op V)

/-- A section of the ideal sheaf is annihilated by the closed immersion. -/
lemma subschemeι_app_idealSheafSection (I : X.IdealSheafData) {V : X.Opens}
    (y : (idealSheafOfModules I).val.obj (op V)) :
    I.subschemeι.app V (idealSheafSection I y) = 0 :=
  DCAG.SheafOfModules.app_kernel_ι_app (subschemeStructureHom I) (op V) y

/-- A section of the structure sheaf over `V` comes from the ideal sheaf exactly when the closed
immersion annihilates it. -/
theorem subschemeι_app_eq_zero_iff_exists_idealSheafSection (I : X.IdealSheafData) {V : X.Opens}
    (r : Γ(X, V)) :
    I.subschemeι.app V r = 0 ↔ ∃ y, idealSheafSection I y = r := by
  refine ⟨fun h ↦ DCAG.SheafOfModules.exists_kernel_section
    (subschemeStructureHom I) (op V) r h, ?_⟩
  rintro ⟨y, rfl⟩
  exact subschemeι_app_idealSheafSection I y

/-- The sections of the ideal sheaf over an affine open `V` are exactly the elements of the ideal
`I.ideal V` that the closed subscheme cuts out there. -/
theorem mem_ideal_iff_exists_idealSheafSection (I : X.IdealSheafData) (V : X.affineOpens)
    (r : Γ(X, (V : X.Opens))) :
    r ∈ I.ideal V ↔ ∃ y, idealSheafSection I y = r := by
  rw [← I.ker_subschemeι_app V]
  exact subschemeι_app_eq_zero_iff_exists_idealSheafSection I r

/-- The inclusion of the ideal sheaf is `𝒪_X`-linear on sections. -/
lemma idealSheafSection_smulSectionMap (I : X.IdealSheafData) {V : X.Opens}
    (y : (idealSheafOfModules I).val.obj (op V)) (c : Γ(X, V)) :
    idealSheafSection I (DCAG.SheafOfModules.smulSectionMap
        (𝒪 := X.sheaf.obj) (h𝒪 := (structureSheafRing X.toRingedSpace).property) y c) =
      c * idealSheafSection I y :=
  ((kernel.ι (subschemeStructureHom I)).val.app (op V)).hom.map_smul c y

/-- The inclusion of the ideal sheaf commutes with the restriction maps. -/
lemma idealSheafSection_resSection (I : X.IdealSheafData) {U : X.Opens} (V : (Over U)ᵒᵖ)
    (y : (idealSheafOfModules I).val.obj (op U)) :
    idealSheafSection I (DCAG.SheafOfModules.resSection
        (𝒪 := X.sheaf.obj) (h𝒪 := (structureSheafRing X.toRingedSpace).property) V y) =
      X.presheaf.map V.unop.hom.op (idealSheafSection I y) :=
  PresheafOfModules.naturality_apply (kernel.ι (subschemeStructureHom I)).val V.unop.hom.op y

/-! ### The rank-one dual basis of a principal ideal sheaf -/

/-- Multiplication by a generating nonzerodivisor is bijective on the sections of the ideal sheaf
over every open subset of the affine open. -/
theorem bijective_smulSectionMap_resSection (I : X.IdealSheafData) (U : X.affineOpens)
    {f : Γ(X, (U : X.Opens))} (hf : I.ideal U = Ideal.span {f})
    (hfnzd : f ∈ nonZeroDivisors Γ(X, (U : X.Opens)))
    {e : (idealSheafOfModules I).val.obj (op (U : X.Opens))} (he : idealSheafSection I e = f)
    (V : (Over (U : X.Opens))ᵒᵖ) :
    Function.Bijective (DCAG.SheafOfModules.smulSectionMap
      (𝒪 := X.sheaf.obj) (h𝒪 := (structureSheafRing X.toRingedSpace).property)
      (DCAG.SheafOfModules.resSection V e)) := by
  have hWU : V.unop.left ≤ (U : X.Opens) := V.unop.hom.le
  have hres : idealSheafSection I (DCAG.SheafOfModules.resSection
      (𝒪 := X.sheaf.obj) (h𝒪 := (structureSheafRing X.toRingedSpace).property) V e) =
      X.presheaf.map (homOfLE hWU).op f := by
    exact (idealSheafSection_resSection ..).trans (congrArg _ he)
  have hmul : ∀ d : Γ(X, V.unop.left),
      idealSheafSection I (DCAG.SheafOfModules.smulSectionMap
          (𝒪 := X.sheaf.obj) (h𝒪 := (structureSheafRing X.toRingedSpace).property)
          (DCAG.SheafOfModules.resSection V e) d) =
        d * X.presheaf.map (homOfLE hWU).op f := by
    intro d
    rw [idealSheafSection_smulSectionMap, hres]
  refine ⟨fun c c' hcc ↦ ?_, fun y ↦ ?_⟩
  · refine (mul_cancel_right_mem_nonZeroDivisors
      (mem_nonZeroDivisors_res U.2 hfnzd hWU)).1 ?_
    rw [← hmul c, ← hmul c', hcc]
  · obtain ⟨c, hcy⟩ := exists_mul_of_subschemeι_app_eq_zero I U hf hfnzd hWU
      (idealSheafSection I y) (subschemeι_app_idealSheafSection I y)
    exact ⟨c, idealSheafSection_injective I (by rw [hmul c, ← hcy])⟩

/-- On an affine open where the ideal is generated by a nonzerodivisor, the section of the ideal
sheaf determined by that generator is a basis of the ideal sheaf as a free module of rank one. -/
def dualBasisOneOfPrincipal (I : X.IdealSheafData) (U : X.affineOpens)
    {f : Γ(X, (U : X.Opens))} (hf : I.ideal U = Ideal.span {f})
    (hfnzd : f ∈ nonZeroDivisors Γ(X, (U : X.Opens))) :
    DCAG.SheafOfModules.DualBasisOne X.sheaf.obj
      (structureSheafRing X.toRingedSpace).property (idealSheafOfModules I) (U : X.Opens) :=
  have hfmem : ∃ y, idealSheafSection I y = f :=
    (mem_ideal_iff_exists_idealSheafSection I U f).1 (hf ▸ Ideal.mem_span_singleton_self f)
  DCAG.SheafOfModules.DualBasisOne.ofSmulBijective _ hfmem.choose
    (bijective_smulSectionMap_resSection I U hf hfnzd hfmem.choose_spec)

/-! ### Local equations define effective Cartier divisors -/

/-- Off the support of the ideal sheaf there is an affine open on which the ideal is the unit
ideal: some section of the ideal does not vanish at the point, and on the basic open where it is
invertible it generates everything. -/
lemma exists_affineOpens_ideal_eq_top (I : X.IdealSheafData) {x : X} (hx : x ∉ I.support) :
    ∃ U : X.affineOpens, x ∈ (U : Set X) ∧ I.ideal U = ⊤ := by
  obtain ⟨U, hxU⟩ := exists_affineOpens_mem x
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hxU, Scheme.mem_zeroLocus_iff] at hx
  simp only [SetLike.mem_coe, not_forall, not_not] at hx
  obtain ⟨g, hgI, hxg⟩ := hx
  refine ⟨X.affineBasicOpen g, hxg, Ideal.eq_top_of_isUnit_mem _ ?_
    (X.toRingedSpace.isUnit_res_basicOpen g)⟩
  rw [← I.map_ideal_basicOpen U g]
  exact Ideal.mem_map_of_mem _ hgI

/-- A closed subscheme that near every point of its support is cut out, on an affine open, by one
nonzerodivisor is an effective Cartier divisor ([Stacks, Tag 01WS]). -/
@[stacks 01WS "(2) implies (1)", ega "IV 21.2.12" "partial"]
theorem isEffectiveCartierDivisor_of_forall_mem_support (I : X.IdealSheafData)
    (h : ∀ x ∈ I.support, ∃ (U : X.affineOpens) (f : Γ(X, (U : X.Opens))),
      x ∈ (U : Set X) ∧ I.ideal U = Ideal.span {f} ∧
        f ∈ nonZeroDivisors Γ(X, (U : X.Opens))) :
    IsEffectiveCartierDivisor I := by
  refine isEffectiveCartierDivisor_of_forall_exists_dualBasisOne I fun x ↦ ?_
  by_cases hx : x ∈ I.support
  · obtain ⟨U, f, hxU, hf, hfnzd⟩ := h x hx
    exact ⟨(U : X.Opens), hxU, ⟨dualBasisOneOfPrincipal I U hf hfnzd⟩⟩
  · obtain ⟨U, hxU, hU⟩ := exists_affineOpens_ideal_eq_top I hx
    refine ⟨(U : X.Opens), hxU, ⟨dualBasisOneOfPrincipal I U
      (f := 1) (by rw [hU, Ideal.span_singleton_one]) (Submonoid.one_mem _)⟩⟩

/-- The empty closed subscheme is an effective Cartier divisor. -/
theorem isEffectiveCartierDivisor_top :
    IsEffectiveCartierDivisor (⊤ : X.IdealSheafData) := by
  exact isEffectiveCartierDivisor_of_forall_mem_support _ fun _ hx ↦ hx.elim

end DCAG.Divisors

end
