/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TensorSectionNonvanishing/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SectionProduct.Basic

/-!
# Nonvanishing loci of products of sections

Let `F` and `G` be modules on a scheme `X`, `e` a global section of `F` and `f` one of `G`.

## Main definitions

* `DCAG.TensorSectionNonvanishing.mulRight` and `DCAG.TensorSectionNonvanishing.mulLeft`:
  multiplication by a global section, as morphisms `F ⟶ F ⊗ G` and `G ⟶ F ⊗ G`.
* `DCAG.TensorSectionNonvanishing.mulSec`: the product of a section of `F` over an open and a global
  section of `G`.
* `DCAG.TensorSectionNonvanishing.unitMul`: the product of two global sections.

## Main results

* `DCAG.TensorSectionNonvanishing.nonvanishingLocus_unitMul` and
  `DCAG.TensorSectionNonvanishing.nonvanishingOpen_unitMul`: if `F` and `G` are invertible, then the
  nonvanishing locus of the product is the intersection of those of `e` and `f` ([Stacks, Tag
  01CY]).
* `DCAG.TensorSectionNonvanishing.nonvanishingLocus_unitMul_subset_left` and
  `DCAG.TensorSectionNonvanishing.nonvanishingLocus_unitMul_subset_right`: one inclusion holds for
  all modules.
* `DCAG.TensorSectionNonvanishing.generates_mulSec`: if the germ of a section generates the stalk of
  `F` and `f` is nonvanishing, then the germ of the product generates that of `F ⊗ G`.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory Category AlgebraicGeometry Opposite MonoidalCategory
open TopologicalSpace
open DCAG.Ample DCAG.ModuleStalk DCAG.SectionProduct

universe u

namespace DCAG.TensorSectionNonvanishing

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

variable {X : Scheme.{u}}

/-! ### Multiplication by a global section -/

/-- Multiplication by a global section `f` of `G`, as a morphism `F ⟶ F ⊗ G`. -/
def mulRight (F : X.Modules) {G : X.Modules} (f : 𝟙_ X.Modules ⟶ G) : F ⟶ F ⊗ G :=
  (ρ_ F).inv ≫ F ◁ f

/-- Multiplication by a global section `e` of `F`, as a morphism `G ⟶ F ⊗ G`. -/
def mulLeft {F : X.Modules} (e : 𝟙_ X.Modules ⟶ F) (G : X.Modules) : G ⟶ F ⊗ G :=
  (λ_ G).inv ≫ e ▷ G

/-- The product of a section of `F` over an open and a global section of `G`. -/
def mulSec (F : X.Modules) {G : X.Modules} (f : 𝟙_ X.Modules ⟶ G) {U : X.Opens} (m : Γ(F, U)) :
    Γ(F ⊗ G, U) :=
  (mulRight F f).app U m

/-- The product of sections commutes with restriction. -/
theorem map_mulSec (F : X.Modules) {G : X.Modules} (f : 𝟙_ X.Modules ⟶ G) {U V : X.Opens}
    (i : V ⟶ U) (m : Γ(F, U)) :
    (F ⊗ G).presheaf.map i.op (mulSec F f m) = mulSec F f (F.presheaf.map i.op m) :=
  (PresheafOfModules.naturality_apply (mulRight F f).val i.op m).symm

/-- The tensor product of two invertible modules is invertible. -/
scoped instance isInvertibleModule_tensorObj (F G : X.Modules) [IsInvertibleModule X F]
    [IsInvertibleModule X G] : IsInvertibleModule X (F ⊗ G) :=
  AlgebraicGeometry.SheafOfModules.isInvertible_tensor X.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) F G

/-- The product of a global section of `F` and a global section of `G`. -/
def unitMul {F G : X.Modules} (e : 𝟙_ X.Modules ⟶ F) (f : 𝟙_ X.Modules ⟶ G) :
    𝟙_ X.Modules ⟶ F ⊗ G :=
  e ≫ mulRight F f

/-- The product of `e` and `f` is `f` multiplied by `e` on the left. -/
theorem unitMul_eq_mulLeft {F G : X.Modules} (e : 𝟙_ X.Modules ⟶ F) (f : 𝟙_ X.Modules ⟶ G) :
    unitMul e f = f ≫ mulLeft e G := by
  rw [unitMul, mulRight, mulLeft, ← Category.assoc,
    MonoidalCategory.rightUnitor_inv_naturality, ← Category.assoc,
    MonoidalCategory.leftUnitor_inv_naturality, Category.assoc, Category.assoc,
    MonoidalCategory.whisker_exchange, MonoidalCategory.unitors_inv_equal]

/-- The section given by `unitMul e f` is the product of the sections given by `e` and `f`. -/
theorem globalSection_unitMul {F G : X.Modules} (e : 𝟙_ X.Modules ⟶ F)
    (f : 𝟙_ X.Modules ⟶ G) :
    globalSection X (F ⊗ G) (unitMul e f) = mulSec F f (globalSection X F e) :=
  globalSection_comp F (F ⊗ G) e (mulRight F f)

/-! ### Stalks -/

/-- Multiplication by a global section of an invertible module is surjective on the stalks where the
section is nonvanishing. -/
theorem surjStalk_mulRight (F : X.Modules) {G : X.Modules} [IsInvertibleModule X G]
    (f : 𝟙_ X.Modules ⟶ G) (x : X)
    (hx : x ∈ nonvanishingLocus G (globalSection X G f)) :
    SurjStalk (mulRight F f) x :=
  (surjStalk_of_inv (ρ_ F).hom_inv_id x).comp
    ((surjStalk_of_mem_nonvanishingLocus G f x hx).whiskerLeft F)

/-- Let the germ of `m` generate the stalk of `F` at `x` and let multiplication by `f` be surjective
on the stalk at `x`. Then the germ of the product of `m` and `f` generates the stalk of `F ⊗ G`. -/
theorem generates_mulSec (F : X.Modules) {G : X.Modules} (f : 𝟙_ X.Modules ⟶ G) {x : X}
    (hsurj : SurjStalk (mulRight F f) x) {U : X.Opens} (hx : x ∈ U) (m : Γ(F, U))
    (hm : ∀ v : TopCat.Presheaf.stalk (C := Ab.{u}) F.presheaf x,
      ∃ r : X.presheaf.stalk x, v = r • (F.presheaf.germ U x hx).hom m)
    (w : TopCat.Presheaf.stalk (C := Ab.{u}) (F ⊗ G).presheaf x) :
    ∃ r : X.presheaf.stalk x,
      w = r • ((F ⊗ G).presheaf.germ U x hx).hom (mulSec F f m) := by
  obtain ⟨v, hv⟩ := hsurj w
  obtain ⟨r, hr⟩ := hm v
  refine ⟨r, ?_⟩
  rw [← hv, hr, mapFun_smul]
  exact congrArg (r • ·) (mapFun_germ _ _ _ _ m)

/-! ### Nonvanishing loci -/

/-- The nonvanishing locus of the image of a section under a morphism is contained in that of the
section. -/
private theorem nonvanishingLocus_comp_subset {A B : X.Modules} (s : 𝟙_ X.Modules ⟶ A)
    (g : A ⟶ B) :
    nonvanishingLocus B (globalSection X B (s ≫ g)) ⊆
      nonvanishingLocus A (globalSection X A s) := by
  intro x hx
  rw [mem_nonvanishingLocus_iff] at hx ⊢
  intro hc
  exact hx ((Γgerm_globalSection_comp A B s g x).symm ▸ mapFun_mem_maximalSmul g x hc)

/-- The nonvanishing locus of the product of `e` and `f` is contained in that of `e` ([EGA, 0
5.5.3]). -/
theorem nonvanishingLocus_unitMul_subset_left {F G : X.Modules} (e : 𝟙_ X.Modules ⟶ F)
    (f : 𝟙_ X.Modules ⟶ G) :
    nonvanishingLocus (F ⊗ G) (globalSection X (F ⊗ G) (unitMul e f)) ⊆
      nonvanishingLocus F (globalSection X F e) :=
  nonvanishingLocus_comp_subset e (mulRight F f)

/-- The nonvanishing locus of the product of `e` and `f` is contained in that of `f` ([EGA, 0
5.5.3]). -/
theorem nonvanishingLocus_unitMul_subset_right {F G : X.Modules} (e : 𝟙_ X.Modules ⟶ F)
    (f : 𝟙_ X.Modules ⟶ G) :
    nonvanishingLocus (F ⊗ G) (globalSection X (F ⊗ G) (unitMul e f)) ⊆
      nonvanishingLocus G (globalSection X G f) := by
  rw [unitMul_eq_mulLeft]
  exact nonvanishingLocus_comp_subset f (mulLeft e G)

/-- For invertible modules, the nonvanishing locus of the product of `e` and `f` is the intersection
of those of `e` and `f` ([Stacks, Tag 01CY]). -/
@[ega "II 4.6.13.1" "(ii)"]
theorem nonvanishingLocus_unitMul {F G : X.Modules} [IsInvertibleModule X F]
    [IsInvertibleModule X G] (e : 𝟙_ X.Modules ⟶ F) (f : 𝟙_ X.Modules ⟶ G) :
    nonvanishingLocus (F ⊗ G) (globalSection X (F ⊗ G) (unitMul e f)) =
      nonvanishingLocus F (globalSection X F e) ∩
        nonvanishingLocus G (globalSection X G f) := by
  refine Set.Subset.antisymm (Set.subset_inter
    (nonvanishingLocus_unitMul_subset_left e f)
    (nonvanishingLocus_unitMul_subset_right e f)) ?_
  rintro x ⟨he, hf⟩
  rw [mem_nonvanishingLocus_iff]
  refine notMem_maximalSmul_of_generates (F ⊗ G) x fun w ↦ ?_
  rw [globalSection_unitMul]
  exact generates_mulSec F f (surjStalk_mulRight F f x hf) (U := ⊤) True.intro
    (globalSection X F e) (fun v ↦ exists_smul_Γgerm F (globalSection X F e) he v) w

/-- For invertible modules, the nonvanishing open of the product of `e` and `f` is the intersection
of those of `e` and `f`. -/
theorem nonvanishingOpen_unitMul {F G : X.Modules} [IsInvertibleModule X F]
    [IsInvertibleModule X G] (e : 𝟙_ X.Modules ⟶ F) (f : 𝟙_ X.Modules ⟶ G) :
    DCAG.NonvanishingOpen.nonvanishingOpen X (F ⊗ G)
          (globalSection X (F ⊗ G) (unitMul e f)) =
      DCAG.NonvanishingOpen.nonvanishingOpen X F (globalSection X F e) ⊓
        DCAG.NonvanishingOpen.nonvanishingOpen X G (globalSection X G f) := by
  refine TopologicalSpace.Opens.ext ?_
  rw [TopologicalSpace.Opens.coe_inf, DCAG.NonvanishingOpen.coe_nonvanishingOpen,
    DCAG.NonvanishingOpen.coe_nonvanishingOpen,
    DCAG.NonvanishingOpen.coe_nonvanishingOpen, nonvanishingLocus_unitMul]

end DCAG.TensorSectionNonvanishing
