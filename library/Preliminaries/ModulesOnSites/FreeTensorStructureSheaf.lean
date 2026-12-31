/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/FreeTensorStructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Preliminaries.ModulesOnSites.GlobalSectionsTensor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentGradedCoprod

/-!
# The sheaf of modules of a free module over the global functions

Let `O` be a sheaf of commutative rings on a site and `A = Γ(C, O)`. The functor `M ↦ M ⊗_A 𝒪` sends
the free module `⨁_I A` to the free sheaf of modules `𝒪^{(I)}`.

## Main definitions

* `DCAG.Cohomology.SiteModules.sectionTensorFreeIso`: the isomorphism `(⨁_I A) ⊗_A 𝒪 ≅ 𝒪^{(I)}`.

## References

* [Stacks Project, Tag 07UX](https://stacks.math.columbia.edu/tag/07UX)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v r

namespace DCAG.Cohomology.SiteModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{max u r} RingCat.{max u r})]
  [HasWeakSheafify J AddCommGrpCat.{max u r}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u r}]
  (O : Sheaf J CommRingCat.{max u r})

/-- The free module `⨁_I A` over the ring `A = Γ(C, O)`. -/
abbrev freeGlobalModule (I : Type (max u r)) : ModuleCat.{max u r} (GlobalFunctionRing O) :=
  ModuleCat.of _ (I →₀ GlobalFunctionRing O)

/-- The `A`-linear maps from `⨁_I A` to `N` are the families of elements of `N` indexed by `I`. -/
def freeGlobalModuleHomEquiv (I : Type (max u r))
    (N : ModuleCat.{max u r} (GlobalFunctionRing O)) :
    (freeGlobalModule O I ⟶ N) ≃ (I → N) where
  toFun f i := f.hom (Finsupp.single i 1)
  invFun s := ModuleCat.ofHom (Finsupp.lsum (GlobalFunctionRing O)
    (fun i => LinearMap.toSpanSingleton (GlobalFunctionRing O) N (s i)))
  left_inv f := by
    refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun i => LinearMap.ext fun a => ?_)
    change Finsupp.lsum (GlobalFunctionRing O) _ (Finsupp.single i a) = f.hom (Finsupp.single i a)
    rw [Finsupp.lsum_single]
    change a • f.hom (Finsupp.single i 1) = _
    rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  right_inv s := by
    funext i
    change Finsupp.lsum (GlobalFunctionRing O) _ (Finsupp.single i 1) = s i
    rw [Finsupp.lsum_single]
    exact LinearMap.toSpanSingleton_apply_one _ _ _

omit [HasWeakSheafify J AddCommGrpCat.{max u r}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u r}] in
/-- The map `⨁_I A ⟶ N` of a family `s` sends the basis vector of `i` to `s i`. -/
@[simp] theorem freeGlobalModuleHomEquiv_symm_single (I : Type (max u r))
    (N : ModuleCat.{max u r} (GlobalFunctionRing O)) (s : I → N) (i : I) :
    ((freeGlobalModuleHomEquiv O I N).symm s).hom (Finsupp.single i 1) = s i :=
  congrFun ((freeGlobalModuleHomEquiv O I N).right_inv s) i

/-- The functor that sends a sheaf of `O`-modules to the families of its global sections indexed by
`I`. -/
def indexedSectionsFunctor (I : Type (max u r)) :
    SheafOfModules.{max u r} (ringSheafOfSite O) ⥤ Type (max u r) where
  obj F := I → F.sections
  map f := ↾(fun s i => SheafOfModules.sectionsMap f (s i))
  map_id _ := rfl
  map_comp _ _ := rfl

omit [HasWeakSheafify J AddCommGrpCat.{max u r}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u r}] in
/-- The functor `indexedSectionsFunctor` acts on each member of a family. -/
@[simp] theorem indexedSectionsFunctor_map_apply (I : Type (max u r))
    {F G : SheafOfModules.{max u r} (ringSheafOfSite O)} (f : F ⟶ G)
    (s : (indexedSectionsFunctor O I).obj F) (i : I) :
    (indexedSectionsFunctor O I).map f s i = SheafOfModules.sectionsMap f (s i) := rfl

/-- The free sheaf of `O`-modules on `I` corepresents the families of global sections indexed by
`I`. -/
def corepresentableByFree (I : Type (max u r)) :
    (indexedSectionsFunctor O I).CorepresentableBy
      (SheafOfModules.free (R := ringSheafOfSite O) I) where
  homEquiv {F} := SheafOfModules.freeHomEquiv F
  homEquiv_comp g f := funext fun i => SheafOfModules.freeHomEquiv_comp_apply f g i

/-- The morphisms `(⨁_I A) ⊗_A 𝒪 ⟶ F` are the families of global sections of `F` indexed by `I`. -/
@[sga "4 IV 11.3.3" "special case"]
def sectionTensorFreeHomEquiv (I : Type (max u r))
    (F : SheafOfModules.{max u r} (ringSheafOfSite O)) :
    ((sectionTensorSheafFunctor.{u, v, max u r, u} O).obj (freeGlobalModule O I) ⟶ F) ≃
      (indexedSectionsFunctor O I).obj F :=
  ((sectionTensorSheafAdjunction.{u, v, max u r, u} O).homEquiv _ F).trans
    (freeGlobalModuleHomEquiv O I _)

omit [HasWeakSheafify J AddCommGrpCat.{max u r}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u r}] in
/-- The bijection `freeGlobalModuleHomEquiv` is compatible with the maps of global sections. -/
theorem freeGlobalModuleHomEquiv_comp_globalSectionsFunctor_map (I : Type (max u r))
    {F G : SheafOfModules.{max u r} (ringSheafOfSite O)} (g : F ⟶ G)
    (θ : freeGlobalModule O I ⟶ (globalSectionsFunctor (ringSheafOfSite O)).obj F) (i : I) :
    freeGlobalModuleHomEquiv O I _ (θ ≫ (globalSectionsFunctor (ringSheafOfSite O)).map g) i =
      SheafOfModules.sectionsMap g (freeGlobalModuleHomEquiv O I _ θ i) := rfl

/-- The bijection `sectionTensorFreeHomEquiv` is natural in `F`, for each index. -/
theorem sectionTensorFreeHomEquiv_comp (I : Type (max u r))
    {F G : SheafOfModules.{max u r} (ringSheafOfSite O)} (g : F ⟶ G)
    (f : (sectionTensorSheafFunctor.{u, v, max u r, u} O).obj (freeGlobalModule O I) ⟶ F)
    (i : I) :
    sectionTensorFreeHomEquiv O I G (f ≫ g) i =
      SheafOfModules.sectionsMap g (sectionTensorFreeHomEquiv O I F f i) := by
  change (freeGlobalModuleHomEquiv O I _)
    ((sectionTensorSheafAdjunction.{u, v, max u r, u} O).homEquiv _ G (f ≫ g)) i = _
  rw [(sectionTensorSheafAdjunction.{u, v, max u r, u} O).homEquiv_naturality_right f g]
  exact freeGlobalModuleHomEquiv_comp_globalSectionsFunctor_map O I g _ i

/-- The bijection `sectionTensorFreeHomEquiv` is natural in `F`. -/
theorem sectionTensorFreeHomEquiv_naturality (I : Type (max u r))
    {F G : SheafOfModules.{max u r} (ringSheafOfSite O)} (g : F ⟶ G)
    (f : (sectionTensorSheafFunctor.{u, v, max u r, u} O).obj (freeGlobalModule O I) ⟶ F) :
    sectionTensorFreeHomEquiv O I G (f ≫ g) =
      (indexedSectionsFunctor O I).map g (sectionTensorFreeHomEquiv O I F f) := by
  funext i
  rw [indexedSectionsFunctor_map_apply]
  apply sectionTensorFreeHomEquiv_comp

/-- The sheaf of modules `(⨁_I A) ⊗_A 𝒪` corepresents the families of global sections indexed by
`I`. -/
def corepresentableBySectionTensorFree (I : Type (max u r)) :
    (indexedSectionsFunctor O I).CorepresentableBy
      ((sectionTensorSheafFunctor.{u, v, max u r, u} O).obj (freeGlobalModule O I)) where
  homEquiv {F} := sectionTensorFreeHomEquiv O I F
  homEquiv_comp g f := by apply sectionTensorFreeHomEquiv_naturality

/-- The isomorphism `(⨁_I A) ⊗_A 𝒪 ≅ 𝒪^{(I)}`. -/
def sectionTensorFreeIso (I : Type (max u r)) :
    (sectionTensorSheafFunctor.{u, v, max u r, u} O).obj (freeGlobalModule O I) ≅
      SheafOfModules.free (R := ringSheafOfSite O) I :=
  (corepresentableBySectionTensorFree O I).uniqueUpToIso (corepresentableByFree O I)

end DCAG.Cohomology.SiteModules
