/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechOfSheavesOfModules/ModuleValuedComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.Topology.Sheaves.Flasque
import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The module-valued Čech complex of a sheaf of modules

For a cover of an open `V` of a topological space carrying a sheaf of rings `R`, this file
builds the Čech complex of a sheaf of `R`-modules as a complex of modules over the ring of
sections `R(V)`, functorially in the sheaf of modules, and records that the abelian sheaf
underlying an injective sheaf of modules is flasque.

## Main definitions

* `SectionRing` is the ring of sections of the structure sheaf on an open subset.
* `coverObject` regards a member of a cover of `V` as an object of the slice over `V`.
* `sectionsPresheafFunctor` sends a sheaf of modules to its restriction to opens over `V`,
  regarded as a presheaf of modules over `R(V)`; `sectionsPresheaf` is its object part.
* `cechComplexFunctorOfCover` is the module-valued Čech complex of a cover of `V`, as a
  functor `SheafOfModules R ⥤ CochainComplex (ModuleCat (SectionRing R V)) ℕ`;
  `cechComplex` is its object part.

## Main results

* `underlying_isFlasque`: the abelian sheaf underlying an injective sheaf of modules is
  flasque.
* `cechComplexFunctorOfCover_obj`: the functorial Čech complex has `cechComplex` as its
  object part.

## References

* [Stacks Project, Tag 01EP](https://stacks.math.columbia.edu/tag/01EP)
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace

universe uX uR uM uI

attribute [local instance] ModuleCat.hasLimitsOfSize
attribute [local instance] AddCommGrpCat.hasLimitsOfSize

namespace DCAG.Cohomology.CechSheaf

/-- The abelian sheaf underlying an injective sheaf of modules is flasque. -/
@[sga "4 V 4.6" "special case"]
public theorem underlying_isFlasque
    {X : Type uX} [TopologicalSpace X]
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{uR}}
    (I : SheafOfModules.{uM} R) [Injective I] :
    TopCat.Sheaf.IsFlasque (X := TopCat.of X)
      (F := ⟨((SheafOfModules.toSheaf R).obj I).obj,
        ((SheafOfModules.toSheaf R).obj I).property⟩) := by
  refine ⟨fun {U V} i ↦ (AddCommGrpCat.epi_iff_surjective _).2 ?_⟩
  change Function.Surjective (I.val.presheaf.map i)
  have h : unop V ≤ unop U := leOfHom i.unop
  rw [Subsingleton.elim i (homOfLE h).op]
  exact DCAG.Cohomology.InjectiveRestriction.injective_restriction_surjective R I h

variable {X : Type uX} [TopologicalSpace X]
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{uR}}
  {ι : Type uI} [UnivLE.{uI, uM}]

/-- The ring of sections of the structure sheaf on an open subset. -/
public abbrev SectionRing (R : Sheaf (Opens.grothendieckTopology X) RingCat.{uR})
    (V : Opens X) := R.obj.obj (op V)

/-- A member of a cover of `V`, regarded as an object of the slice category over `V`. -/
public def coverObject {V : Opens X} (U : ι → Opens X) (hU : V = ⨆ i, U i)
    (i : ι) : Over V :=
  Over.mk (homOfLE (show U i ≤ V from hU ▸ le_iSup U i))

/-- Restriction to opens over `V`, regarded as a presheaf of modules over `R(V)`, as a
functor in the sheaf of modules. -/
public noncomputable def sectionsPresheafFunctor (V : Opens X) :
    SheafOfModules.{uM} R ⥤ ((Over V)ᵒᵖ ⥤ ModuleCat.{uM} (SectionRing R V)) :=
  SheafOfModules.overFunctor R V ⋙
    SheafOfModules.forget (R.over V) ⋙
      PresheafOfModules.forgetToPresheafModuleCat
        (op (Over.mk (𝟙 V))) (Over.mkIdTerminal.op)

/-- A sheaf of `R`-modules, restricted to opens over `V` and regarded as a presheaf
of modules over `R(V)`. -/
public noncomputable def sectionsPresheaf (V : Opens X) (I : SheafOfModules.{uM} R) :
    (Over V)ᵒᵖ ⥤ ModuleCat.{uM} (SectionRing R V) :=
  (sectionsPresheafFunctor V).obj I

/-- The module-valued Čech complex of the cover `U` of `V`, as a functor in the sheaf of
modules. Its `map_id` and `map_comp` are those of a composite of functors. -/
public noncomputable def cechComplexFunctorOfCover
    (V : Opens X) (U : ι → Opens X) (hU : V = ⨆ i, U i) :
    SheafOfModules.{uM} R ⥤ CochainComplex (ModuleCat.{uM} (SectionRing R V)) ℕ :=
  sectionsPresheafFunctor V ⋙
    CategoryTheory.cechComplexFunctor (fun i ↦ coverObject U hU i)

/-- The module-valued Čech complex of `I` for the cover `U` of `V`. -/
public noncomputable def cechComplex
    (V : Opens X) (U : ι → Opens X) (hU : V = ⨆ i, U i)
    (I : SheafOfModules.{uM} R) :
    CochainComplex (ModuleCat.{uM} (SectionRing R V)) ℕ :=
  (CategoryTheory.cechComplexFunctor (fun i ↦ coverObject U hU i)).obj
    (sectionsPresheaf V I)

/-- The functorial Čech complex has `cechComplex` as its object part. -/
@[simp]
public theorem cechComplexFunctorOfCover_obj
    (V : Opens X) (U : ι → Opens X) (hU : V = ⨆ i, U i)
    (I : SheafOfModules.{uM} R) :
    (cechComplexFunctorOfCover V U hU).obj I = cechComplex V U hU I :=
  rfl

end DCAG.Cohomology.CechSheaf

end
