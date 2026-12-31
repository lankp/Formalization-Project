/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechOfSheavesOfModules/
ModuleValuedAlternatingComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.CechOfSheavesOfModules.ModuleValuedAlternatingComplex
public import Preliminaries.CohomologyOfSheaves.CechOfSheavesOfModules.SliceSiteComparison
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Preliminaries.CohomologyOfSheaves.Cech.AlternatingHomotopyEquivalence

/-!
# The alternating Čech complex computes module-valued Čech cohomology, linearly

Let `X` be a topological space carrying a sheaf of rings `R`, let `V` be an open subset, let
`U : ι → Opens X` be a cover of `V` and let `I` be a sheaf of `R`-modules. The Čech cohomology of
`I` for that cover is the homology of `DCAG.Cohomology.CechSheaf.cechComplex`, a complex of
`R(V)`-modules built on the slice site over `V`.  The alternating Čech complex of `R(V)`-modules
`DCAG.Cohomology.CechSheaf.alternatingModuleComplex` maps `R(V)`-linearly to it, and this map
induces an isomorphism on homology in `ModuleCat R(V)`.  So the alternating complex, or the ordered
one, computes the Čech cohomology as a module.

## Main definitions

* `DCAG.Cohomology.CechSheaf.toCochainMod`: taking the family of components of a cochain of the
  slice model, as a morphism of `R(V)`-modules.
* `DCAG.Cohomology.CechSheaf.cechComplexModuleIso`: the slice model is isomorphic to the explicit
  Čech complex of `R(V)`-modules.
* `DCAG.Cohomology.CechSheaf.alternatingInclusionToCechComplex`: the `R(V)`-linear inclusion of
  the alternating Čech complex into the slice model.
* `DCAG.Cohomology.CechSheaf.cechModuleComplexForget` and
  `DCAG.Cohomology.CechSheaf.alternatingModuleComplexForget`: forgetting the module structures
  recovers the Čech complex and the alternating Čech complex of abelian groups.
* `DCAG.Cohomology.CechSheaf.alternatingCechHomologyModuleIso` and
  `DCAG.Cohomology.CechSheaf.orderedCechHomologyModuleIso`: **the module-valued Čech cohomology
  of the cover is the homology of the alternating, equivalently of the ordered, Čech complex**, as
  `R(V)`-modules, in every degree.

## Main results

* `DCAG.Cohomology.CechSheaf.mcomp_smul` and
  `DCAG.Cohomology.CechSheaf.toCochainFun_smul`: taking components of a cochain of the slice
  model is `R(V)`-linear.
* `DCAG.Cohomology.CechSheaf.alternatingModuleInclusion_forget`: forgetting the module
  structures, the `R(V)`-linear inclusion is the canonical inclusion
  `DCAG.Cech.alternatingCechInclusion`.
* `DCAG.Cohomology.CechSheaf.quasiIsoAt_alternatingModuleInclusion` and
  `DCAG.Cohomology.CechSheaf.quasiIsoAt_alternatingInclusionToCechComplex`: the inclusions of the
  alternating Čech complex into the explicit model and into the slice model are quasi-isomorphisms
  of complexes of `R(V)`-modules.

## References

* [Stacks Project, Tag 01FH](https://stacks.math.columbia.edu/tag/01FH)
* [Stacks Project, Tag 01FJ](https://stacks.math.columbia.edu/tag/01FJ)
* [Stacks Project, Tag 01FM](https://stacks.math.columbia.edu/tag/01FM)
* [Stacks Project, Tag 01EP](https://stacks.math.columbia.edu/tag/01EP)
* [Stacks Project, Tag 01XD](https://stacks.math.columbia.edu/tag/01XD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.CategoryTheory.CechComplex
open DCAG.Cohomology.Basis (res)

universe uX uR uM

attribute [local instance] ModuleCat.hasLimitsOfSize
attribute [local instance] AddCommGrpCat.hasLimitsOfSize
attribute [local implicit_reducible] CechCochains.Cochain
attribute [local implicit_reducible] DCAG.Cohomology.CechSheaf.cechComplex

namespace DCAG.Cohomology.CechSheaf

noncomputable section

variable {X : Type uX} [TopologicalSpace X]
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{uR}}
  {ι : Type uM}
  (V : Opens X) (U : ι → Opens X) (hU : V = ⨆ i, U i) (I : SheafOfModules.{uM} R)

/-! ### Taking components is linear -/

/-- Taking the component of a cochain of the module-valued Čech complex at a tuple is
`R(V)`-linear. -/
theorem mcomp_smul {n : ℕ} (a : SectionRing R V)
    (s : ToType (((cechComplexFunctor (coverObject U hU)).obj (sectionsPresheaf V I)).X n))
    (x : Fin (n + 1) → ι) :
    letI := sectionsModuleOfLE V I (inter_le_covered V U hU x)
    mcomp V U hU I (a • s) x = a • mcomp V U hU I s x := by
  let := sectionsModuleOfLE V I (inter_le_covered V U hU x)
  let := sectionsModuleOfLE V I (leOfHom (inter (coverObject U hU) x).hom)
  have h1 : rawcomp V U hU I (a • s) x = a • rawcomp V U hU I s x :=
    map_smul (π (coverObject U hU) (sectionsPresheaf V I) n x).hom a s
  have h2 : mcomp V U hU I (a • s) x =
      res (abSections I) (inter_coverObject_left V U hU x).ge (a • rawcomp V U hU I s x) :=
    congrArg (res (abSections I) _) h1
  rw [h2]
  exact res_smul V I (inter_le_covered V U hU x)
    (leOfHom (inter (coverObject U hU) x).hom) (inter_coverObject_left V U hU x).ge a _

/-- Taking the family of components of a cochain of the module-valued Čech complex is
`R(V)`-linear. -/
theorem toCochainFun_smul {n : ℕ} (a : SectionRing R V)
    (s : ToType (((cechComplexFunctor (coverObject U hU)).obj (sectionsPresheaf V I)).X n)) :
    letI := cochainModule V U hU I n
    toCochainFun V U hU I (a • s) = a • toCochainFun V U hU I s := by
  let := cochainModule V U hU I n
  funext x
  let := sectionsModuleOfLE V I (cechInter_le_covered V U hU x)
  let := sectionsModuleOfLE V I (inter_le_covered V U hU x)
  rw [cochain_smul_apply V U hU I n a _ x, toCochainFun_apply, toCochainFun_apply,
    mcomp_smul V U hU I a s x]
  exact res_smul V I (cechInter_le_covered V U hU x) (inter_le_covered V U hU x)
    (DCAG.Cech.cechComplexInter_eq (X := TopCat.of X) U x).ge a _

/-- **Taking components, degreewise and `R(V)`-linearly.** The morphism of `R(V)`-modules sending
a cochain of the slice model to the family of its components over the intersections. -/
def toCochainMod (n : ℕ) :
    (cechComplex.{uX, uR, uM, uM} V U hU I).X n ⟶ cechCochainModuleObj V U hU I n :=
  letI := cochainModule V U hU I n
  ModuleCat.ofHom
    { toFun := toCochainFun V U hU I
      map_add' := fun s t ↦ funext fun x ↦
        (congrArg (res (abSections I) _) (mcomp_add V U hU I s t x)).trans (map_add _ _ _)
      map_smul' := toCochainFun_smul V U hU I }

/-- Taking components is an isomorphism of `R(V)`-modules in every degree. -/
instance isIso_toCochainMod (n : ℕ) : IsIso (toCochainMod V U hU I n) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    ⟨toCochainFun_injective V U hU I, toCochainFun_surjective V U hU I⟩

/-- **Taking components is a morphism of complexes of `R(V)`-modules.** -/
theorem toCochainMod_comm (n : ℕ) :
    toCochainMod V U hU I n ≫ cechModuleDiff V U hU I n =
      (cechComplex.{uX, uR, uM, uM} V U hU I).d n (n + 1) ≫ toCochainMod V U hU I (n + 1) :=
  ModuleCat.hom_ext <| LinearMap.ext fun s ↦ funext fun y ↦ (toCochainFun_md V U hU I s y).symm

/-- **The slice model is the explicit Čech complex of `R(V)`-modules.** The module-valued Čech
complex of the cover is isomorphic, as a cochain complex of `R(V)`-modules, to the explicit Čech
complex on families of sections; in each degree the isomorphism takes a cochain to the family of
its components over the intersections. -/
def cechComplexModuleIso :
    cechComplex.{uX, uR, uM, uM} V U hU I ≅ cechModuleComplex V U hU I :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ asIso (toCochainMod V U hU I n))
    (by
      rintro n _ (rfl : n + 1 = _)
      rw [cechModuleComplex_d]
      exact toCochainMod_comm V U hU I n)

/-- In each degree the bridge is `toCochainMod`. -/
@[simp]
theorem cechComplexModuleIso_hom_f (n : ℕ) :
    (cechComplexModuleIso V U hU I).hom.f n = toCochainMod V U hU I n := rfl

/-- **The inclusion of the alternating Čech complex into the slice model.** The inclusion of the
alternating Čech complex of `R(V)`-modules into the module-valued Čech complex of the cover. -/
def alternatingInclusionToCechComplex :
    alternatingModuleComplex V U hU I ⟶ cechComplex.{uX, uR, uM, uM} V U hU I :=
  alternatingModuleInclusion V U hU I ≫ (cechComplexModuleIso V U hU I).inv

/-! ### Forgetting the module structures -/

/-- Forgetting the module structures in the usual explicit Čech complex of `R(V)`-modules recovers
the Čech complex of abelian groups. -/
def cechModuleComplexForget :
    ((forget₂ (ModuleCat.{uM} (SectionRing R V)) AddCommGrpCat.{uM}).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (cechModuleComplex V U hU I) ≅
      DCAG.Cech.cechComplex (X := TopCat.of X) U (abSections I) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (by
    rintro p q (rfl : p + 1 = q)
    simp only [Iso.refl_hom, Functor.mapHomologicalComplex_obj_d, cechModuleComplex_d,
      DCAG.Cech.cechComplex_d]
    exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl))

/-- Forgetting the module structures in the alternating Čech complex of `R(V)`-modules recovers
the alternating Čech complex `DCAG.Cech.alternatingCechComplex` of abelian groups. -/
def alternatingModuleComplexForget :
    ((forget₂ (ModuleCat.{uM} (SectionRing R V)) AddCommGrpCat.{uM}).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (alternatingModuleComplex V U hU I) ≅
      DCAG.Cech.alternatingCechComplex (X := TopCat.of X) U (abSections I) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (by
    rintro p q (rfl : p + 1 = q)
    simp only [Iso.refl_hom, Functor.mapHomologicalComplex_obj_d, alternatingModuleComplex_d,
      DCAG.Cech.alternatingCechComplex_d]
    exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl))

/-- **Forgetting the module structures, the `R(V)`-linear inclusion of the alternating Čech
complex is the canonical inclusion `DCAG.Cech.alternatingCechInclusion`.** -/
theorem alternatingModuleInclusion_forget :
    (alternatingModuleComplexForget V U hU I).inv ≫
        ((forget₂ (ModuleCat.{uM} (SectionRing R V)) AddCommGrpCat.{uM}).mapHomologicalComplex
          (ComplexShape.up ℕ)).map (alternatingModuleInclusion V U hU I) ≫
        (cechModuleComplexForget V U hU I).hom =
      DCAG.Cech.alternatingCechInclusion (X := TopCat.of X) U (abSections I) := by
  ext p s
  rfl

/-! ### Čech cohomology as a module -/

section LinearOrdered

variable [LinearOrder ι]

/-- Forgetting the module structures, the `R(V)`-linear inclusion of the alternating Čech complex
induces an isomorphism on homology ([Stacks, Tag 01FM]). -/
theorem isIso_homologyMap_map_alternatingModuleInclusion (p : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (((forget₂ (ModuleCat.{uM} (SectionRing R V)) AddCommGrpCat.{uM}).mapHomologicalComplex
        (ComplexShape.up ℕ)).map (alternatingModuleInclusion V U hU I)) p) := by
  have hAb : IsIso (HomologicalComplex.homologyMap
      (DCAG.Cech.alternatingCechInclusion (X := TopCat.of X) U (abSections I)) p) := by
    obtain ⟨e, he⟩ := DCAG.Cech.alternatingCechInclusion_homotopyEquivalence
      (X := TopCat.of X) U (abSections I)
    rw [← he]
    exact (e.toHomologyIso p).isIso_hom
  rwa [← alternatingModuleInclusion_forget V U hU I, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp, isIso_comp_left_iff, isIso_comp_right_iff] at hAb

/-- Forgetting the module structures, the `R(V)`-linear inclusion of the alternating Čech complex
is a quasi-isomorphism in every degree `p`. -/
instance quasiIsoAt_map_alternatingModuleInclusion (p : ℕ) :
    QuasiIsoAt
      (((forget₂ (ModuleCat.{uM} (SectionRing R V)) AddCommGrpCat.{uM}).mapHomologicalComplex
        (ComplexShape.up ℕ)).map (alternatingModuleInclusion V U hU I)) p :=
  (quasiIsoAt_iff_isIso_homologyMap _ p).2
    (isIso_homologyMap_map_alternatingModuleInclusion V U hU I p)

/-- **The alternating Čech complex computes Čech cohomology, `R(V)`-linearly.** For a linearly
ordered index type the inclusion of the alternating Čech complex of `R(V)`-modules into the usual
explicit one is a quasi-isomorphism of complexes of `R(V)`-modules. -/
instance quasiIsoAt_alternatingModuleInclusion (p : ℕ) :
    QuasiIsoAt (alternatingModuleInclusion V U hU I) p :=
  (HomologicalComplex.quasiIsoAt_map_iff_of_preservesHomology
    (alternatingModuleInclusion V U hU I)
    (forget₂ (ModuleCat.{uM} (SectionRing R V)) AddCommGrpCat.{uM}) p).1
    (quasiIsoAt_map_alternatingModuleInclusion V U hU I p)

/-- The inclusion of the alternating Čech complex into the slice model is a quasi-isomorphism of
complexes of `R(V)`-modules. -/
instance quasiIsoAt_alternatingInclusionToCechComplex (p : ℕ) :
    QuasiIsoAt (alternatingInclusionToCechComplex V U hU I) p := by
  rw [quasiIsoAt_iff_isIso_homologyMap, alternatingInclusionToCechComplex,
    HomologicalComplex.homologyMap_comp]
  infer_instance

/-- **The alternating Čech complex computes the module-valued Čech cohomology of the cover, as a
module.** For a linearly ordered index type the homology of the alternating Čech complex of
`R(V)`-modules is the module-valued Čech cohomology of the slice model, in every degree, as
`R(V)`-modules. -/
def alternatingCechHomologyModuleIso (p : ℕ) :
    (alternatingModuleComplex V U hU I).homology p ≅
      (cechComplex.{uX, uR, uM, uM} V U hU I).homology p :=
  asIso (HomologicalComplex.homologyMap (alternatingInclusionToCechComplex V U hU I) p)

/-- **The ordered Čech complex computes the module-valued Čech cohomology of the cover, as a
module.** A cochain of the ordered Čech complex is given on strictly increasing tuples only; this
complex is isomorphic to the alternating one by `alternatingIsoOrderedModuleComplex`. -/
def orderedCechHomologyModuleIso (p : ℕ) :
    (orderedModuleComplex V U hU I).homology p ≅
      (cechComplex.{uX, uR, uM, uM} V U hU I).homology p :=
  HomologicalComplex.homologyMapIso (orderedIsoAlternatingModuleComplex V U hU I) p ≪≫
    alternatingCechHomologyModuleIso V U hU I p

end LinearOrdered

end

end DCAG.Cohomology.CechSheaf

end
