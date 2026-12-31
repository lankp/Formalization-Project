/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Meromorphic/DenominatorSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Support
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.SheavesOfModules.SupportSection
public import SchemeTheory.Divisors.LocalDenominator
public import SchemeTheory.Divisors.Meromorphic.DenominatorRule

/-!
# The two cokernels of the ideal of denominators are supported on a nowhere dense closed set

Let `X` be a scheme, `L` an invertible sheaf of `𝒪_X`-modules, `s` a meromorphic section of `L` and
`I` its ideal of denominators. The cokernel of `I ⟶ 𝒪_X` is supported on a closed nowhere dense
subset of `X`. If `s` is regular, so is the cokernel of `I ⟶ L` ([Stacks, Tag 02P0]).

## Main results

* `AlgebraicGeometry.denominatorIdeal_inclusion_support`
* `AlgebraicGeometry.denominatorIdeal_section_support`
* `AlgebraicGeometry.supp_cokernel_subset`
* `AlgebraicGeometry.exists_isAffineOpen_nhds_denominator_numerator`
* `AlgebraicGeometry.numerator_mem_nonZeroDivisors`: if `s` is a regular meromorphic section and `b
  · s = a · g` with `b` a nonzerodivisor, then `a` is a nonzerodivisor
* `AlgebraicGeometry.surjective_denominatorIdealIota_app`: where a denominator of `s` is invertible,
  the inclusion of the ideal of denominators is surjective on sections
* `AlgebraicGeometry.surjective_denominatorIdealMul_app`
* `CategoryTheory.Limits.exists_map_pullback_snd_eq_iff`

## References

* [Stacks Project, Tag 02P0](https://stacks.math.columbia.edu/tag/02P0)
* [Stacks Project, Tag 01AU](https://stacks.math.columbia.edu/tag/01AU)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 03HN](https://stacks.math.columbia.edu/tag/03HN)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.Sheaves.RingedToposModules
open scoped nonZeroDivisors

universe v u

namespace PresheafOfModules

/-- Restricting twice is restricting along the composite. -/
theorem restrictₛₗ_restrictₛₗ {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{u}}
    (M : PresheafOfModules.{u} R) {U V W : Cᵒᵖ} (i : U ⟶ V) (j : V ⟶ W) (x : M.obj U) :
    M.restrictₛₗ j (M.restrictₛₗ i x) = M.restrictₛₗ (i ≫ j) x :=
  (PresheafOfModules.map_comp_apply M i j x).symm

end PresheafOfModules

namespace CategoryTheory.Limits

open CategoryTheory.ConcreteCategory

/-- Let `G` be a functor into a concrete category which preserves the pullback of `g` and `h`. An
element of `G.obj B` is the image of an element of `G.obj (pullback g h)` under the second
projection exactly when it agrees, after `G.map h`, with the image of some element of `G.obj A`
under `G.map g`. -/
theorem exists_map_pullback_snd_eq_iff {C : Type*} [Category C] {D : Type*} [Category.{v} D]
    {FD : D → D → Type*} {DD : D → Type v} [∀ X Y, FunLike (FD X Y) (DD X) (DD Y)]
    [ConcreteCategory.{v} D FD]
    (G : C ⥤ D) {A B S : C} (g : A ⟶ S) (h : B ⟶ S)
    [HasPullback g h] [PreservesLimit (cospan g h) G]
    [HasPullback (G.map g) (G.map h)]
    [PreservesLimit (cospan (G.map g) (G.map h)) (forget D)]
    (b : ToType (G.obj B)) :
    (∃ d : ToType (G.obj (pullback g h)), G.map (pullback.snd g h) d = b) ↔
      ∃ a : ToType (G.obj A), G.map g a = G.map h b := by
  constructor
  · rintro ⟨d, rfl⟩
    refine ⟨G.map (pullback.fst g h) d, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← G.map_comp,
      ← G.map_comp, pullback.condition]
  · rintro ⟨a, hab⟩
    refine ⟨(PreservesPullback.iso G g h).inv (Concrete.pullbackMk _ _ a b hab), ?_⟩
    rw [← ConcreteCategory.comp_apply, PreservesPullback.iso_inv_snd,
      Concrete.pullbackMk_snd]

end CategoryTheory.Limits

namespace DCAG.Meromorphic

section Space

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  [HasSheafify (Opens.grothendieckTopology T) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology T).WEqualsLocallyBijective AddCommGrpCat.{u}]
  {M N : SheafOfModules.{u} R}

/-- If `f` is surjective on sections over every open inside `W`, then every section of `cokernel f`
restricts to zero on a neighbourhood of each point of `W`. -/
theorem exists_nhds_map_cokernel_eq_zero (f : M ⟶ N) (W : Opens T)
    (hsurj : ∀ V : Opens T, V ≤ W → Function.Surjective ((f.val.app (op V)).hom))
    (U : Opens T) (t : (cokernel f).val.obj (op U)) (x : T) (hxU : x ∈ U) (hxW : x ∈ W) :
    ∃ (V : Opens T) (hVU : V ≤ U), x ∈ V ∧
      ((cokernel f).val.map (homOfLE hVU).op).hom t = 0 := by
  obtain ⟨S, hS, hSprop⟩ := DCAG.SheafOfModules.EpiMono.exists_covering_of_epi
    (cokernel.π f) (V := U) t
  rw [Opens.mem_grothendieckTopology] at hS
  obtain ⟨V₁, g, hg, hxV₁⟩ := hS x hxU
  obtain ⟨n, hn⟩ := hSprop g hg
  have h21 : V₁ ⊓ W ≤ V₁ := inf_le_left
  have h2U : V₁ ⊓ W ≤ U := h21.trans g.le
  refine ⟨V₁ ⊓ W, h2U, ⟨hxV₁, hxW⟩, ?_⟩
  obtain ⟨d, hd⟩ := hsurj (V₁ ⊓ W) inf_le_right ((N.val.map (homOfLE h21).op).hom n)
  have hnn : ((cokernel.π f).val.app (op V₁)).hom n
      = ((cokernel f).val.map g.op).hom t := hn
  have step1 : ((cokernel f).val.map (homOfLE h21).op).hom
        (((cokernel.π f).val.app (op V₁)).hom n)
      = ((cokernel.π f).val.app (op (V₁ ⊓ W))).hom
          ((N.val.map (homOfLE h21).op).hom n) :=
    (PresheafOfModules.naturality_apply (cokernel.π f).val (homOfLE h21).op n).symm
  have step2 : ((cokernel f).val.map (homOfLE h21).op).hom
        (((cokernel f).val.map g.op).hom t)
      = ((cokernel f).val.map (homOfLE h2U).op).hom t := by
    exact (PresheafOfModules.map_comp_apply _ g.op (homOfLE h21).op t).symm
  have step3 : ((cokernel.π f).val.app (op (V₁ ⊓ W))).hom
      ((f.val.app (op (V₁ ⊓ W))).hom d) = 0 :=
    congrArg (fun (m : M ⟶ cokernel f) => ((m.val.app (op (V₁ ⊓ W))).hom d))
      (cokernel.condition (f := f))
  rw [← step2, ← hnn, step1, ← hd]
  exact step3

end Space

end DCAG.Meromorphic

namespace AlgebraicGeometry

/-- The structure sheaf of `X`, as a sheaf of rings. -/
local notation "𝓡" X:max =>
  DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X) (Scheme.sheaf X)

/-- The sheaf `K_X` of meromorphic functions on `X`, as a sheaf of rings. -/
local notation "𝓚" X:max =>
  DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X)
    (Scheme.totalQuotientSheaf X)

variable (X : Scheme.{u})

/-- The germ of a restricted section is the germ of the section. -/
theorem sectionGerm_val_map (F : SheafOfModules.{u} (𝓡 X))
    {U V : X.Opens} (hle : V ≤ U) (x : X) (hx : x ∈ V)
    (t : F.val.obj (op U)) :
    (⟨F.val, F.isSheaf⟩ : RingedSpace.ModuleSheaf.{u} X.toRingedSpace).sectionGerm V x hx
        ((F.val.map (homOfLE hle).op).hom t)
      = (⟨F.val, F.isSheaf⟩ : RingedSpace.ModuleSheaf.{u} X.toRingedSpace).sectionGerm U x
          (hle hx) t :=
  TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u}) F.val.presheaf (homOfLE hle) x hx t

/-- If every point outside `Z` has a neighbourhood `W` such that `f` is surjective on sections over
every open inside `W`, then the support of `cokernel f` is contained in `Z`. -/
theorem supp_cokernel_subset {M N : SheafOfModules.{u} (𝓡 X)}
    (f : M ⟶ N) (Z : Set X)
    (h : ∀ x : X, x ∉ Z → ∃ W : X.Opens, x ∈ W ∧
      ∀ V : X.Opens, V ≤ W → Function.Surjective ((f.val.app (op V)).hom)) :
    (⟨(cokernel f).val, (cokernel f).isSheaf⟩ :
      RingedSpace.ModuleSheaf.{u} X.toRingedSpace).supp ⊆ Z := by
  intro x hx
  rw [RingedSpace.ModuleSheaf.mem_supp_iff] at hx
  obtain ⟨U, t, hxU, hne⟩ := hx
  by_contra hxZ
  obtain ⟨W, hxW, hsurj⟩ := h x hxZ
  obtain ⟨V, hVU, hxV, hzero⟩ := DCAG.Meromorphic.exists_nhds_map_cokernel_eq_zero
    f W hsurj U t x hxU hxW
  refine hne ((sectionGerm_val_map X (cokernel f) hVU x hxV t).symm.trans ?_)
  rw [hzero]
  exact map_zero _

/-- A point of an affine open lies in the closure of the part of it where a nonzerodivisor is
invertible. -/
theorem mem_closure_inf_basicOpen_of_mem_nonZeroDivisors {U : X.Opens} (hU : IsAffineOpen U)
    {b : Γ(X, U)} (hb : b ∈ (Γ(X, U))⁰) {y : X} (hy : y ∈ U) :
    y ∈ closure ((U ⊓ X.basicOpen b : X.Opens) : Set X) := by
  rw [mem_closure_iff]
  intro O hO hyO
  have hWU : (⟨O ∩ (U : Set X), hO.inter U.isOpen⟩ : X.Opens) ≤ U := fun z hz => hz.2
  have hWne : (⟨O ∩ (U : Set X), hO.inter U.isOpen⟩ : X.Opens) ≠ ⊥ :=
    (Opens.ne_bot_iff_nonempty _).mpr ⟨y, hyO, hy⟩
  obtain ⟨z, hzW, hzb⟩ :=
    (Opens.ne_bot_iff_nonempty _).mp
      (inf_basicOpen_ne_bot_of_mem_nonZeroDivisors hU hb hWU hWne)
  exact ⟨z, hzW.1, hzW.2, hzb⟩

/-- The complement of a dense open set is nowhere dense. -/
theorem isNowhereDense_compl_of_dense {Z : Set X} (hZ : IsOpen Z) (hd : Dense Z) :
    IsNowhereDense Zᶜ := by
  rw [(hZ.isClosed_compl).isNowhereDense_iff, interior_compl, hd.closure_eq, Set.compl_univ]

/-- A section is invertible on every open subset of its basic open set. -/
theorem isUnit_presheaf_map_of_le_basicOpen {V U : X.Opens} (b : Γ(X, V))
    (hUb : U ≤ X.basicOpen b) (hUV : U ≤ V) :
    IsUnit (X.presheaf.map (homOfLE hUV).op b) := by
  have h0 : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le b)).op b) :=
    X.toRingedSpace.isUnit_res_basicOpen b
  have h1 := h0.map (CommRingCat.Hom.hom (X.presheaf.map (homOfLE hUb).op))
  rwa [← CommRingCat.comp_apply, ← X.presheaf.map_comp] at h1

variable (L : SheafOfModules.{u} (𝓡 X))
  (s : MeromorphicSection X.sheaf L)

/-- A denominator of `s` over `V` restricts to a denominator over every smaller open. -/
theorem meromorphicSectionMul_app_res_eq {V U : X.Opens} (hUV : U ≤ V) (b : Γ(X, V))
    (t : L.val.obj (op V))
    (ht : ((meromorphicSectionMul X L s).val.app (op V)).hom b
      = ((toMeromorphicSectionSheafAsModule X L).val.app (op V)).hom t) :
    ((meromorphicSectionMul X L s).val.app (op U)).hom
        (X.presheaf.map (homOfLE hUV).op b)
      = ((toMeromorphicSectionSheafAsModule X L).val.app (op U)).hom
          (L.val.restrictₛₗ (homOfLE hUV).op t) :=
  (PresheafOfModules.naturality_apply (meromorphicSectionMul X L s).val
      (homOfLE hUV).op b).trans
    ((congrArg (fun z : (meromorphicSectionSheafAsModule X L).val.obj (op V) =>
        (((meromorphicSectionSheafAsModule X L).val.map (homOfLE hUV).op).hom z)) ht).trans
      (PresheafOfModules.naturality_apply (toMeromorphicSectionSheafAsModule X L).val
        (homOfLE hUV).op t).symm)

/-- A denominator `b` with `b · s = t` gives the denominator `c * b` with `(c * b) · s = c • t`. -/
private theorem meromorphicSectionMul_app_mul_eq (U : X.Opens)
    (b c : (𝓡 X).obj.obj (op U))
    (t : L.val.obj (op U))
    (heq : ((meromorphicSectionMul X L s).val.app (op U)).hom b
      = ((toMeromorphicSectionSheafAsModule X L).val.app (op U)).hom t) :
    ((meromorphicSectionMul X L s).val.app (op U)).hom (c * b)
      = ((toMeromorphicSectionSheafAsModule X L).val.app (op U)).hom (c • t) := by
  have h1 := ((meromorphicSectionMul X L s).val.app (op U)).hom.map_smul c b
  have h2 := ((toMeromorphicSectionSheafAsModule X L).val.app (op U)).hom.map_smul c t
  exact h1.trans ((congrArg (c • ·) heq).trans h2.symm)

/-- Where a denominator of `s` is invertible, the inclusion of the ideal of denominators is
surjective on sections. -/
theorem surjective_denominatorIdealIota_app (U : X.Opens)
    (b : (𝓡 X).obj.obj (op U))
    (hunit : IsUnit b) (t : L.val.obj (op U))
    (heq : ((meromorphicSectionMul X L s).val.app (op U)).hom b
      = ((toMeromorphicSectionSheafAsModule X L).val.app (op U)).hom t) :
    Function.Surjective ((denominatorIdealι X L s).val.app (op U)).hom := by
  intro g
  obtain ⟨v, hv⟩ := hunit.exists_left_inv
  obtain ⟨c, hc⟩ : ∃ c : (𝓡 X).obj.obj (op U), c * b =
      show (𝓡 X).obj.obj (op U) from g :=
    ⟨(show (𝓡 X).obj.obj (op U) from g) * v, by rw [mul_assoc, hv, mul_one]⟩
  refine (exists_denominatorIdeal_inclusion_app_eq_iff X L s U g).mpr ⟨c • t, ?_⟩
  rw [← meromorphicSectionMul_app_mul_eq X L s U b c t heq, hc]

/-- `AlgebraicGeometry.surjective_denominatorIdealIota_app` with the denominator given over a
larger open set and the open set taken inside its basic open set. -/
theorem surjective_denominatorIdealIota_app_of_le_basicOpen {V : X.Opens} (b : Γ(X, V))
    (t : L.val.obj (op V))
    (ht : ((meromorphicSectionMul X L s).val.app (op V)).hom b
      = ((toMeromorphicSectionSheafAsModule X L).val.app (op V)).hom t)
    {U : X.Opens} (hUb : U ≤ X.basicOpen b) :
    Function.Surjective ((denominatorIdealι X L s).val.app (op U)).hom :=
  surjective_denominatorIdealIota_app X L s U
    (X.presheaf.map (homOfLE (hUb.trans (X.basicOpen_le b))).op b)
    (isUnit_presheaf_map_of_le_basicOpen X b hUb _)
    (L.val.restrictₛₗ (homOfLE (hUb.trans (X.basicOpen_le b))).op t)
    (meromorphicSectionMul_app_res_eq X L s (hUb.trans (X.basicOpen_le b)) b t ht)

/-- If a map of sheaves of modules is surjective on sections over every open inside
`V y ⊓ X.basicOpen (c y)`, for affine neighbourhoods `V y` of `y` and nonzerodivisors `c y`, then
its cokernel is supported on a closed nowhere dense set. -/
private theorem exists_isClosed_isNowhereDense_supp_cokernel_subset
    {M N : SheafOfModules.{u} (𝓡 X)}
    (f : M ⟶ N) (V : X → X.Opens) (c : ∀ x, Γ(X, V x)) (hxV : ∀ x, x ∈ V x)
    (hVaff : ∀ x, IsAffineOpen (V x)) (hc : ∀ x, c x ∈ (Γ(X, V x))⁰)
    (hsurj : ∀ (y : X) (U : X.Opens), U ≤ V y ⊓ X.basicOpen (c y) →
      Function.Surjective ((f.val.app (op U)).hom)) :
    ∃ T : Set X, IsClosed T ∧ IsNowhereDense T ∧
      (⟨(cokernel f).val, (cokernel f).isSheaf⟩ :
        RingedSpace.ModuleSheaf.{u} X.toRingedSpace).supp ⊆ T := by
  refine ⟨((⨆ y : X, (V y ⊓ X.basicOpen (c y)) : X.Opens) : Set X)ᶜ,
    (Opens.isOpen _).isClosed_compl, ?_, ?_⟩
  · refine isNowhereDense_compl_of_dense X (Opens.isOpen _) fun y => ?_
    exact closure_mono
      (fun z hz => le_iSup (fun x : X => V x ⊓ X.basicOpen (c x)) y hz)
      (mem_closure_inf_basicOpen_of_mem_nonZeroDivisors X (hVaff y) (hc y) (hxV y))
  · refine supp_cokernel_subset X f _ fun x hx => ?_
    rw [Set.notMem_compl_iff] at hx
    obtain ⟨y, hy⟩ := Opens.mem_iSup.mp hx
    exact ⟨V y ⊓ X.basicOpen (c y), hy, hsurj y⟩

/-- For an invertible sheaf of modules `L` and a meromorphic section `s` of `L`, the cokernel of the
inclusion of the ideal of denominators of `s` in the structure sheaf is supported on a closed
nowhere dense subset ([Stacks, Tag 02P0]). -/
@[stacks 02P0 "support of the first cokernel"]
theorem denominatorIdeal_inclusion_support
    (hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj (𝓡 X).property L) :
    ∃ T : Set X, IsClosed T ∧ IsNowhereDense T ∧
      (⟨(cokernel (denominatorIdealι X L s)).val,
        (cokernel (denominatorIdealι X L s)).isSheaf⟩ :
          RingedSpace.ModuleSheaf.{u} X.toRingedSpace).supp ⊆ T := by
  choose V hxV hVaff b hb hnd t ht using fun x : X =>
    exists_isAffineOpen_nhds_isNowhereDense_denominator X L hL s x
  exact exists_isClosed_isNowhereDense_supp_cokernel_subset X (denominatorIdealι X L s) V b hxV
    hVaff hb fun y U hU =>
      surjective_denominatorIdealIota_app_of_le_basicOpen X L s (b y) (t y) (ht y)
        (hU.trans inf_le_right)

/-- `AlgebraicGeometry.oneTmulMeromorphicSectionSheaf_app_apply` on a scalar multiple, with the
multiplicand rewritten along the way. -/
theorem oneTmulMeromorphicSectionSheaf_app_smul (V : (Opens X)ᵒᵖ)
    (c : (𝓡 X).obj.obj V)
    {y y' : L.val.obj V} (hy : y = y') :
    ((oneTmulMeromorphicSectionSheaf X L).app V).hom (c • y)
      = ((toMeromorphicSectionSheafAsModule X L).val.app V).hom (c • y') := by
  subst hy
  exact oneTmulMeromorphicSectionSheaf_app_apply X L V _

/-- An invertible sheaf of modules on a scheme has a single generator near every point, one whose
restriction to every smaller open generates there as well. -/
theorem exists_nhds_section_forall_surjective_smul_of_isInvertible
    (hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj (𝓡 X).property L) (x : X) :
    ∃ (W : X.Opens) (_ : x ∈ W) (g : L.val.obj (op W)),
      ∀ (V : X.Opens) (hVW : V ≤ W), Function.Surjective
        (fun c : (𝓡 X).obj.obj (op V) => c • (L.val.restrictₛₗ (homOfLE hVW).op g)) := by
  have hloc : ∀ y : X.toRingedSpace.carrier,
      IsLocalRing (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk X.toRingedSpace y) :=
    fun y => X.isLocalRing y
  have hinv : DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L := hL
  obtain ⟨W, hxW, g, hbij⟩ := DCAG.SheafOfModules.exists_bijective_smul_of_isInvertible
    (X := X.toRingedSpace) L x
  exact ⟨W, hxW, g, fun V hVW => (hbij V hVW).surjective⟩

/-- A generator of `L` and a representative of `s` in the presheaf `K_X ⊗_{𝒪_X} L`, the second
on a neighbourhood inside the domain of the first. -/
theorem exists_nhds_generator_and_representative
    (hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj (𝓡 X).property L) (x : X) :
    ∃ (W₀ : X.Opens) (g : L.val.obj (op W₀)),
      (∀ (V : X.Opens) (hVW : V ≤ W₀), Function.Surjective
        (fun c : (𝓡 X).obj.obj (op V) => c • (L.val.restrictₛₗ (homOfLE hVW).op g))) ∧
      ∃ (W : X.Opens) (_ : W ≤ W₀), x ∈ W ∧
        ∃ z : (meromorphicTensorPresheaf X L).obj (op W),
          ((toSheafifyMeromorphicTensor X L).app (op W)).hom z = s.eval (op W) := by
  have h1 := exists_nhds_section_forall_surjective_smul_of_isInvertible X L hL x
  have h2 := exists_nhds_toSheafifyMeromorphicTensor_app_eq X L s x
  obtain ⟨W₀, hxW₀, g₀, hsurj⟩ := h1
  obtain ⟨W₁, hxW₁, z, hz⟩ := h2
  have h3 := toSheafifyMeromorphicTensor_app_restrict_eq X L s
    (inf_le_right : W₀ ⊓ W₁ ≤ W₁) z hz
  exact ⟨W₀, g₀, hsurj, W₀ ⊓ W₁, inf_le_left, ⟨hxW₀, hxW₁⟩, _, h3⟩

/-- Around every point of a scheme there is an *affine* open `V` carrying a section `g` of `L` which
generates the sections of `L` over every open inside `V`, a nonzerodivisor `b ∈ Γ(X, V)` and a
section `a ∈ Γ(X, V)` with `b · s = a · g`. -/
theorem exists_isAffineOpen_nhds_denominator_numerator
    (hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj (𝓡 X).property L) (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ IsAffineOpen V ∧ ∃ g : L.val.obj (op V),
      (∀ (U : X.Opens) (hUV : U ≤ V), Function.Surjective
        (fun c : (𝓡 X).obj.obj (op U) => c • (L.val.restrictₛₗ (homOfLE hUV).op g))) ∧
      ∃ b ∈ (Γ(X, V))⁰,
        ∃ a : (𝓡 X).obj.obj (op V),
          ((meromorphicSectionMul X L s).val.app (op V)).hom b
            = ((toMeromorphicSectionSheafAsModule X L).val.app (op V)).hom (a • g) := by
  have h0 := exists_nhds_generator_and_representative X L s hL x
  obtain ⟨W₀, g₀, hsurj, W, hWW₀, hxW, z, hz⟩ := h0
  have h1 := DCAG.Meromorphic.exists_forall_smul_eval_eq_oneTmul
    (Opens.grothendieckTopology X) X.toTotalQuotientSheaf.hom
    (𝓚 X).property
    L.val (L.val.restrictₛₗ (homOfLE hWW₀).op g₀) (hsurj W hWW₀) z s hz
  obtain ⟨u, hgen⟩ := h1
  have h2 := X.exists_isAffineOpen_nhds_isFraction_totalQuotientSheaf (U := W) u hxW
  obtain ⟨V, hVW, hVaff, hxV, a, b, hb, hbu, heq⟩ := h2
  refine ⟨V, hxV, hVaff, L.val.restrictₛₗ (homOfLE (hVW.trans hWW₀)).op g₀,
    fun U hUV => ?_, b, hb, a, ?_⟩
  · rw [PresheafOfModules.restrictₛₗ_restrictₛₗ]
    exact hsurj U (hUV.trans (hVW.trans hWW₀))
  · have h3 := hgen (op V) (homOfLE hVW).op b a heq
    have hrest : ((L.val.map (homOfLE hVW).op).hom
          (L.val.restrictₛₗ (homOfLE hWW₀).op g₀) : L.val.obj (op V))
        = L.val.restrictₛₗ (homOfLE (hVW.trans hWW₀)).op g₀ :=
      PresheafOfModules.restrictₛₗ_restrictₛₗ L.val _ _ g₀
    refine ((meromorphicSectionMul_val_app X L s (op V) b).trans
      ((DCAG.Meromorphic.unitHomEquiv_symm_val_app_apply _ _ s (op V) _).trans
        (h3.trans ?_)))
    exact oneTmulMeromorphicSectionSheaf_app_smul X L (op V) a hrest

/-- For a regular meromorphic section, multiplication by it is injective on the sections of the
structure sheaf over every open set. -/
theorem meromorphicSectionMul_app_injective
    (hs : IsRegularMeromorphicSection X.sheaf L s) (V : (Opens X)ᵒᵖ) :
    Function.Injective ((meromorphicSectionMul X L s).val.app V).hom := fun p q hpq =>
  toTotalQuotientSheaf_app_injective X V.unop
    (SheafOfModules.app_injective_of_mono hs V
      ((meromorphicSectionMul_val_app X L s V p).symm.trans
        (hpq.trans (meromorphicSectionMul_val_app X L s V q))))

/-- If `s` is a regular meromorphic section and `b · s = a · g` with `b` a nonzerodivisor, then `a`
is a nonzerodivisor. -/
theorem numerator_mem_nonZeroDivisors (hs : IsRegularMeromorphicSection X.sheaf L s)
    {V : X.Opens} {b : Γ(X, V)} (hb : b ∈ (Γ(X, V))⁰)
    {a : (𝓡 X).obj.obj (op V)}
    {g : L.val.obj (op V)}
    (heq : ((meromorphicSectionMul X L s).val.app (op V)).hom b
      = ((toMeromorphicSectionSheafAsModule X L).val.app (op V)).hom (a • g)) :
    (show Γ(X, V) from a) ∈ (Γ(X, V))⁰ := by
  refine mem_nonZeroDivisors_iff_right.mpr fun c hc => ?_
  refine mem_nonZeroDivisors_iff_right.mp hb c ?_
  refine meromorphicSectionMul_app_injective X L s hs (op V) ?_
  have h3 : ((show (𝓡 X).obj.obj (op V) from c) • (a • g) : L.val.obj (op V)) = 0 := by
    rw [smul_smul,
      show (show (𝓡 X).obj.obj (op V) from c) * a = 0 from hc, zero_smul]
  refine (meromorphicSectionMul_app_mul_eq X L s V b
    (show (𝓡 X).obj.obj (op V) from c) _ heq).trans ?_
  rw [h3, map_zero]
  exact (map_zero _).symm

/-- A section of `L` over `V` is the product of `s` with a denominator exactly when it is in the
image of multiplication by `s` on the ideal of denominators. -/
theorem exists_denominatorIdealMul_app_eq_iff (V : Opens X) (t : L.val.obj (op V)) :
    (∃ d : (denominatorIdeal X L s).val.obj (op V),
      (denominatorIdealMul X L s).val.app (op V) d = t) ↔
    (∃ f : (SheafOfModules.unit (𝓡 X)).val.obj (op V),
      (meromorphicSectionMul X L s).val.app (op V) f =
        (toMeromorphicSectionSheafAsModule X L).val.app (op V) t) :=
  exists_map_pullback_snd_eq_iff
    (_root_.SheafOfModules.evaluation (𝓡 X) (op V))
    (meromorphicSectionMul X L s) (toMeromorphicSectionSheafAsModule X L) t

/-- If `b · s = a · g` with `g` a generator of `L(U)` and `a` a unit, then every section of `L` over
`U` is `d · s` for a denominator `d` of `s`. -/
theorem surjective_denominatorIdealMul_app (U : Opens X)
    (b : (𝓡 X).obj.obj (op U))
    (a : (𝓡 X).obj.obj (op U))
    (hau : IsUnit a) (g : L.val.obj (op U))
    (hg : Function.Surjective (fun c : (𝓡 X).obj.obj (op U) => c • g))
    (heq : ((meromorphicSectionMul X L s).val.app (op U)).hom b
      = ((toMeromorphicSectionSheafAsModule X L).val.app (op U)).hom (a • g)) :
    Function.Surjective ((denominatorIdealMul X L s).val.app (op U)).hom := by
  intro l
  obtain ⟨e, he⟩ := hg l
  obtain ⟨v, hv⟩ := hau.exists_left_inv
  refine (exists_denominatorIdealMul_app_eq_iff X L s U l).mpr ⟨e * v * b, ?_⟩
  have h3 : ((e * v) • (a • g) : L.val.obj (op U)) = l := by
    rw [smul_smul, mul_assoc, hv, mul_one]
    exact he
  rw [← h3]
  exact meromorphicSectionMul_app_mul_eq X L s U b (e * v) _ heq

/-- `AlgebraicGeometry.meromorphicSectionMul_app_res_eq` in the normal form `b · s = a · g`:
restricting the equation multiplies the restricted generator by the restricted numerator. -/
theorem meromorphicSectionMul_app_res_smul_eq {V U : X.Opens} (hUV : U ≤ V) (b : Γ(X, V))
    (a : (𝓡 X).obj.obj (op V))
    (g : L.val.obj (op V))
    (ht : ((meromorphicSectionMul X L s).val.app (op V)).hom b
      = ((toMeromorphicSectionSheafAsModule X L).val.app (op V)).hom (a • g)) :
    ((meromorphicSectionMul X L s).val.app (op U)).hom
        (X.presheaf.map (homOfLE hUV).op b)
      = ((toMeromorphicSectionSheafAsModule X L).val.app (op U)).hom
          (((𝓡 X).obj.map (homOfLE hUV).op a) • (L.val.restrictₛₗ (homOfLE hUV).op g)) :=
  (meromorphicSectionMul_app_res_eq X L s hUV b (a • g) ht).trans
    (congrArg (fun y : L.val.obj (op U) =>
        ((toMeromorphicSectionSheafAsModule X L).val.app (op U)).hom y)
      (PresheafOfModules.map_smul L.val (homOfLE hUV).op a g))

/-- For an invertible sheaf of modules `L` and a *regular* meromorphic section `s` of `L`, the
cokernel of multiplication by `s` on the ideal of denominators of `s` is supported on a closed
nowhere dense subset ([Stacks, Tag 02P0]). -/
@[stacks 02P0 "support of the second cokernel"]
theorem denominatorIdeal_section_support
    (hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj (𝓡 X).property L)
    (hs : IsRegularMeromorphicSection X.sheaf L s) :
    ∃ T : Set X, IsClosed T ∧ IsNowhereDense T ∧
      (⟨(cokernel (denominatorIdealMul X L s)).val,
        (cokernel (denominatorIdealMul X L s)).isSheaf⟩ :
          RingedSpace.ModuleSheaf.{u} X.toRingedSpace).supp ⊆ T := by
  choose V hxV hVaff g hgsurj b hb a heq using fun x : X =>
    exists_isAffineOpen_nhds_denominator_numerator X L s hL x
  have ha : ∀ x : X, (show Γ(X, V x) from a x) ∈ (Γ(X, V x))⁰ := fun x =>
    numerator_mem_nonZeroDivisors X L s hs (hb x) (heq x)
  refine exists_isClosed_isNowhereDense_supp_cokernel_subset X (denominatorIdealMul X L s) V
    (fun x => show Γ(X, V x) from a x) hxV hVaff ha fun y U hU => ?_
  exact surjective_denominatorIdealMul_app X L s U
    (X.presheaf.map (homOfLE (hU.trans inf_le_left)).op (b y))
    (((𝓡 X).obj.map (homOfLE (hU.trans inf_le_left)).op) (a y))
    (isUnit_presheaf_map_of_le_basicOpen X (show Γ(X, V y) from a y) (hU.trans inf_le_right)
      (hU.trans inf_le_left))
    (L.val.restrictₛₗ (homOfLE (hU.trans inf_le_left)).op (g y))
    (hgsurj y U (hU.trans inf_le_left))
    (meromorphicSectionMul_app_res_smul_eq X L s (hU.trans inf_le_left)
      (b y) (a y) (g y) (heq y))

end AlgebraicGeometry
