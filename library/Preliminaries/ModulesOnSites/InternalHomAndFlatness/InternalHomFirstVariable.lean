/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/InternalHomAndFlatness/InternalHomFirstVariable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomVariance
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.InternalHomSiteVariance.FirstVariable
public import Preliminaries.ModulesOnSites.InternalHomAndFlatness.SheafTensorHom
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence

/-!
# The internal Hom is left exact in the first variable

## References

* [Stacks Project, Tag 0GMY](https://stacks.math.columbia.edu/tag/0GMY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.SheafOfModules.InternalHom

universe v u

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable (O : Sheaf J CommRingCat.{max u v})

/-- The morphism `Hom(F, G) ⟶ Hom(F', G)` of `f : F' ⟶ F`. -/
noncomputable def sheafInternalHomMapLeft
    {F F' G : _root_.SheafOfModules.{max u v} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)}
    (f : F' ⟶ F) :
    siteSheafInternalHom J O F G ⟶ siteSheafInternalHom J O F' G :=
  ⟨DCAG.PresheafOfModules.InternalHom.internalHomMapLeft O.obj f.val⟩

/-- The functor `F ↦ Hom(F, G)` to the opposite category. -/
noncomputable def siteInternalHomFirstFunctor
    (G : _root_.SheafOfModules.{max u v} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) :
    _root_.SheafOfModules.{max u v} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O) ⥤
      (_root_.SheafOfModules.{max u v}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O))ᵒᵖ where
  obj F := op (siteSheafInternalHom J O F G)
  map f := (sheafInternalHomMapLeft J O f).op
  map_id _ := Quiver.Hom.unop_inj (by ext; rfl)
  map_comp _ _ := Quiver.Hom.unop_inj (by ext; rfl)

/-- The functor `F ↦ Hom(F, G)` takes colimits to limits. -/
@[sga "4 IV 12.2" "partial, special case"]
noncomputable instance siteInternalHomFirstFunctor_preservesColimitsOfShape
    (G : _root_.SheafOfModules.{max u v} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O))
    (I : Type*) [Category I] :
    PreservesColimitsOfShape I (siteInternalHomFirstFunctor J O G) :=
  inferInstanceAs (PreservesColimitsOfShape I (sheafInternalHomFunctor J O G))

section LeftExact

/-- The site is essentially small in the universe `max u v`. -/
local instance essentiallySmall_of_module_universe : EssentiallySmall.{max u v} C :=
  essentiallySmallSelf.{max u v, v, u} C

/-- Presheaves of abelian groups have a sheafification. -/
local instance hasSheafify_addCommGrpCat : HasSheafify J AddCommGrpCat.{max u v} :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{max u v, v, u} J

/-- Sheafification inverts the locally bijective morphisms. -/
local instance wEqualsLocallyBijective_addCommGrpCat :
    J.WEqualsLocallyBijective AddCommGrpCat.{max u v} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{v, max u v, u,
    max (u + 1) (v + 1), max u v} J

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
private theorem siteInternalHomFirstFunctor_preservesZeroMorphisms
    (G : _root_.SheafOfModules.{max u v} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) :
    (siteInternalHomFirstFunctor J O G).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_preserves_initial_object

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- An epimorphism `F₁ ⟶ F` gives a monomorphism `Hom(F, G) ⟶ Hom(F₁, G)`. -/
theorem sheafInternalHomMapLeft_mono_of_epi
    {F₁ F G : _root_.SheafOfModules.{max u v} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)}
    (g : F₁ ⟶ F) [Epi g] :
    Mono (sheafInternalHomMapLeft J O (G := G) g) := by
  have := siteInternalHomFirstFunctor_preservesZeroMorphisms J O G
  have hepi : Epi ((siteInternalHomFirstFunctor J O G).map g) :=
    epi_of_isColimit_cofork <| (CokernelCofork.ofπ g (kernel.condition g)).mapIsColimit
      (Abelian.epiIsCokernelOfKernel (KernelFork.ofι _ (kernel.condition g)) (kernelIsKernel g))
      (siteInternalHomFirstFunctor J O G)
  exact (op_epi_iff _).1 hepi

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- An exact sequence `F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` gives an exact sequence
`Hom(F₃, G) ⟶ Hom(F₂, G) ⟶ Hom(F₁, G)`. -/
@[stacks 0GMY "exactness in the middle, first variable"]
theorem sheafInternalHomMapLeft_exact_of_exact_epi
    (S : ShortComplex
      (_root_.SheafOfModules.{max u v} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)))
    (G : _root_.SheafOfModules.{max u v} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O))
    (hS : S.Exact) [Epi S.g] :
    ∃ h : sheafInternalHomMapLeft J O (G := G) S.g ≫
        sheafInternalHomMapLeft J O (G := G) S.f = 0,
      (ShortComplex.mk (sheafInternalHomMapLeft J O (G := G) S.g)
        (sheafInternalHomMapLeft J O (G := G) S.f) h).Exact := by
  let H := siteInternalHomFirstFunctor J O G
  have := siteInternalHomFirstFunctor_preservesZeroMorphisms J O G
  exact ⟨(S.map H).unop.zero,
    (hS.map_of_epi_of_preservesCokernel H inferInstance inferInstance).unop⟩

end LeftExact

end DCAG.SheafOfModules.InternalHom
