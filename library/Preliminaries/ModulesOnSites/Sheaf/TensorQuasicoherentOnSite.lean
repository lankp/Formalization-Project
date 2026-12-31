/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorQuasicoherentOnSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationTransport
import Preliminaries.ModulesOnSites.Sheaf.TensorFiniteness
import Preliminaries.ModulesOnSites.Sheaf.TensorGlobalPresentation
import Preliminaries.ModulesOnSites.Sheaf.TensorRaisedRestriction

/-!
# Tensor products of quasi-coherent sheaves of modules

## References

* [Stacks Project, Tag 03L6](https://stacks.math.columbia.edu/tag/03L6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w t

namespace DCAG.SheafOfModules.TensorLocalProperties

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The lift to a larger universe commutes with restriction to an object. -/
noncomputable def uliftOverIso {R : Sheaf J RingCat.{w}} (N : SheafOfModules.{w} R) (V : C) :
    SheafOfModules.uliftForPresentation.{max u v, v, w, w, t} (N.over V) ≅
      (SheafOfModules.uliftForPresentation.{u, v, w, w, t} N).over V :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun _ ↦ Iso.refl _) (by intro X Y f; ext x; rfl))

variable (J) [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- If `F|_V` and `G|_V` have global presentations, then so does `(F ⊗ G)|_V`. -/
private theorem hasGlobalPresentation_tensorSheaf_over (R : Sheaf J CommRingCat.{w})
    (F G : SheafOfModules.{w} (CategoryTheory.Sheaf.toRingCat J R)) (V : C)
    (hF : (F.over V).HasGlobalPresentation) (hG : (G.over V).HasGlobalPresentation) :
    ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).obj F).obj G).over
        V).HasGlobalPresentation := by
  have h1 : HasSheafify (J.over V) AddCommGrpCat.{max u v w} :=
    GrothendieckTopology.hasSheafify_addCommGrpCat.{max u v w, v, max u v} (J.over V)
  have h2 : (J.over V).WEqualsLocallyBijective AddCommGrpCat.{max u v w} :=
    AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{max u v w,
      max u v, v} (J.over V)
  have h3 : HasSheafify J AddCommGrpCat.{max u v w} :=
    GrothendieckTopology.hasSheafify_addCommGrpCat.{max u v w, v, u} J
  have h4 : J.WEqualsLocallyBijective AddCommGrpCat.{max u v w} :=
    AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{max u v w, u, v} J
  have e (N : SheafOfModules.{w} (CategoryTheory.Sheaf.toRingCat J R)) :=
    uliftOverIso.{u, v, w, max u v w} N V
  exact DCAG.SheafOfModules.TensorRaised.hasGlobalPresentation_of_tensorIso.{max u v, v, w}
    (R.over V) (F.over V) (G.over V) _
    (e _ ≪≫ (SheafOfModules.overFunctor.{max u v w}
      (CategoryTheory.Sheaf.toRingCat J R) V).mapIso
        (DCAG.SheafOfModules.UliftTensor.uliftTensorSheafIso.{u, v, w, max u v w} F G) ≪≫
      (DCAG.SheafOfModules.TensorRaised.tensorOverRaisedIso.{u, v, w, max u v w} R V _ _).symm ≪≫
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{max u v, v, w, max u v w, max u v w}
        (R.over V)).mapIso (e F)).app _ ≪≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{max u v, v, w, max u v w, max u v w}
          (R.over V)).obj _).mapIso (e G)).symm)
    hF hG

/-- The tensor product of two quasi-coherent sheaves of modules is quasi-coherent. -/
@[stacks 03L6 "quasi_coherent", ega "I 9.1.1" "more general"]
theorem tensorSheaf_isQuasicoherentOnSite (R : Sheaf J CommRingCat.{w})
    (F G : SheafOfModules.{w} (CategoryTheory.Sheaf.toRingCat J R))
    [SheafOfModules.IsQuasicoherentOnSite F] [SheafOfModules.IsQuasicoherentOnSite G] :
    SheafOfModules.IsQuasicoherentOnSite
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).obj F).obj G) := by
  classical
  obtain ⟨IA, UA, hUA, hA⟩ :=
    (DCAG.SheafOfModules.isQuasicoherentOnSite_iff_exists_cover_hasGlobalPresentation
      F).1 inferInstance
  obtain ⟨IB, UB, hUB, hB⟩ :=
    (DCAG.SheafOfModules.isQuasicoherentOnSite_iff_exists_cover_hasGlobalPresentation
      G).1 inferInstance
  let I := Σ i : IA, Σ j : IB, {V : C // Nonempty ((V ⟶ UA i) × (V ⟶ UB j))}
  let Y : I → C := fun z ↦ z.2.2.1
  have hY : J.CoversTop Y := by
    intro W
    exact J.transitive (hUA W) (Sieve.ofObjects Y W) (by
      intro V f hf
      refine J.superset_covering ?_ (hUB V)
      intro Z g hg
      obtain ⟨i, ⟨bb⟩⟩ := (Sieve.mem_ofObjects_iff UA f).mp hf
      obtain ⟨j, ⟨cc⟩⟩ := (Sieve.mem_ofObjects_iff UB g).mp hg
      exact (Sieve.mem_ofObjects_iff Y (g ≫ f)).2 ⟨⟨i, j, Z, ⟨(g ≫ bb, cc)⟩⟩, ⟨𝟙 Z⟩⟩)
  refine (DCAG.SheafOfModules.isQuasicoherentOnSite_iff_exists_cover_hasGlobalPresentation
    _).2 ⟨I, Y, hY, fun z ↦ ?_⟩
  exact hasGlobalPresentation_tensorSheaf_over J R F G (Y z)
    (DCAG.SheafOfModules.GlobalPresentationTransport.hasGlobalPresentation_overMap F
      (Classical.choice z.2.2.2).1 (hA z.1))
    (DCAG.SheafOfModules.GlobalPresentationTransport.hasGlobalPresentation_overMap G
      (Classical.choice z.2.2.2).2 (hB z.2.1))

end DCAG.SheafOfModules.TensorLocalProperties
