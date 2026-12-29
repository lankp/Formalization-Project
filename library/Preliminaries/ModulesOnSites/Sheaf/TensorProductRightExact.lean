/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorProductRightExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Sheaf.TensorRaisedSymmetry

public import Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Preliminaries.ModulesOnSites.Sheaf.TensorLocallyFree
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Tensor products of sheaves of modules are right exact, and preserve global presentations

Let `O` be a sheaf of commutative rings on a site `(C, J)` and let `R` be the underlying sheaf
of rings.  The tensor product of two sheaves of `R`-modules is the sheafification of the
objectwise tensor product of the underlying presheaves of modules
(`DCAG.SheafOfModules.Tensor.sheafTensor`, Stacks 0GMW).  This file proves that
this bifunctor preserves all colimits in each variable, and deduces the statement about global
presentations: if `F` and `G` are each a cokernel of a map between coproducts of copies of the
structure sheaf (Stacks 03DE(6)), then so is `F ⊗ G`.

The colimit statement is the mathematical engine; the presentation statement is the global
half of the assertion of Stacks 0GNC that a tensor product of quasi-coherent modules is
quasi-coherent.

## Main definitions

* `DCAG.SheafOfModules.TensorLocalProperties.tensorSheafRight` and
  `DCAG.SheafOfModules.TensorLocalProperties.tensorSheafLeft` are the two partial applications
  `F ⊗ -` and `- ⊗ G` of the tensor product of sheaves of modules.
* `DCAG.SheafOfModules.TensorLocalProperties.sheafifyTensorRightIso` and
  `DCAG.SheafOfModules.TensorLocalProperties.sheafifyTensorLeftIso` compare these functors,
  precomposed with sheafification, with the objectwise tensor product followed by
  sheafification.

## Main results

* `CategoryTheory.Limits.preservesZeroMorphisms_of_isIso_counit`: if `L ⊣ ι` with the counit an
  isomorphism, then a functor out of the target of `L` preserves zero morphisms as soon as its
  composite with `L` does.  The colimit version of this is Mathlib's
  `CategoryTheory.Adjunction.preservesColimitsOfSize_iff`, which is used rather than reproved.
* `DCAG.SheafOfModules.TensorLocalProperties.preservesColimits_tensorSheafRight` and
  `DCAG.SheafOfModules.TensorLocalProperties.preservesColimits_tensorSheafLeft`: the tensor
  product of sheaves of modules preserves colimits in each variable.  In particular it is
  right exact.

## Implementation notes

Colimit preservation cannot be read off from the definition of the tensor product: the
sheafification functor `L` preserves colimits, being a left adjoint, and the objectwise tensor
product `P ⊗ -` on presheaves of modules preserves colimits, but the forgetful functor from
sheaves to presheaves that sits between them does not.  What repairs this is Stacks 0GMW:
`_root_.PresheafOfModules.sheafificationTensorIso` identifies `L P ⊗ L Q` with
`L (P ⊗ Q)`, so `L ⋙ (F ⊗ -)` is isomorphic to `(F.val ⊗ -) ⋙ L`, which does preserve
colimits.  `CategoryTheory.Adjunction.preservesColimitsOfSize_iff` then transfers that back
to `F ⊗ -` itself, using that the right adjoint of sheafification is fully faithful, i.e. that
sheaves of modules form a reflective subcategory of presheaves of modules.

The passage from presentations of `F` and of `G` to a presentation of `F ⊗ G` uses right
exactness twice.  Writing `F = coker (aF : QF ⟶ PF)` and `G = coker (aG : QG ⟶ PG)`, the map
`PF ⊗ PG ⟶ PF ⊗ G` is a cokernel of `PF ⊗ QG ⟶ PF ⊗ PG` and the map `PF ⊗ G ⟶ F ⊗ G` is a
cokernel of `QF ⊗ G ⟶ PF ⊗ G`; the two are composed by
`CategoryTheory.Limits.isColimitCokernelCoforkCompOfLift`, whose lifting hypothesis is
discharged here by `aF ⊗ 𝟙`, both composites in question being `aF ⊗ aG`.  This is the step
that the analogous argument for a cokernel of a single morphism cannot perform, since there a
lift of the generators of the source along the presentation of the target is extra
information.

The module universe and the universe of the structure sheaf agree throughout, because that is
the generality in which `DCAG.SheafOfModules.Tensor.sheafTensor` and the
monoidal structure on presheaves of modules are available.  Consequently the conclusion is
stated as an explicit cokernel-of-coproducts datum rather than as
`SheafOfModules.HasGlobalPresentation`, which asks for that datum after the universe lift
`SheafOfModules.uliftForPresentation`.

**Relation to the other tensor products of sheaves of modules in this library.**  There are
three parallel constructions of the sheafified tensor product here, none of them bridged to the
others: `DCAG.SheafOfModules.Tensor.sheafTensor` of
`Preliminaries.ModulesOnSites.Tensor`, which is the one used by this file and by
`DCAG.SheafOfModules.TensorLocalProperties.tensorSheaf_isLocallyFreeOnSite`;
`DCAG.SheafOfModules.Tensor.sheafTensor` of
`Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor`, which keeps the module and
ring universes independent; and `DCAG.SheafOfModules.Tensor.sheafTensor` of
  `DCAG.Ch17.Sec16.Tag05NA`.
For the third of these both statements proved here are already available in stronger or
different form: colimit preservation is
`DCAG.SheafOfModules.TensorColimits.tensorLeft_preservesColimits` (Stacks 05NB, at
independent universes) and the tensored presentation is
`DCAG.SheafOfModules.TensorPresentations.exact_tensorSheaf_presentations_on_site`, stated as
exactness of a three-term complex and so requiring that the category of sheaves of modules be
abelian.  Neither transfers to `DCAG.SheafOfModules.Tensor.sheafTensor` without a comparison
isomorphism between
the constructions, which does not exist yet; and the cofan-and-cofork form proved here, unlike
the exactness form, needs no abelian structure, which is what the global-presentation predicate
`SheafOfModules.HasGlobalPresentation` is phrased to avoid.

## References

* [Stacks Project, Tag 0GMW](https://stacks.math.columbia.edu/tag/0GMW)
* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
* [Stacks Project, Tag 0GNC](https://stacks.math.columbia.edu/tag/0GNC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.SheafOfModules

universe u v w

namespace CategoryTheory.Limits

/-- Let `L ⊣ ι` be an adjunction whose counit is an isomorphism.  A functor out of the target
of `L` preserves zero morphisms as soon as `L` and the composite `L ⋙ Φ` do: every morphism in
the target is conjugate, by the counit, to the image under `L` of a morphism upstairs.

This is the zero-morphism companion of Mathlib's
`CategoryTheory.Adjunction.preservesColimitsOfSize_iff`. -/
lemma preservesZeroMorphisms_of_isIso_counit
    {A B D : Type*} [Category A] [Category B] [Category D]
    [HasZeroMorphisms A] [HasZeroMorphisms B] [HasZeroMorphisms D]
    {L : A ⥤ B} {ι : B ⥤ A} (adj : L ⊣ ι) [IsIso adj.counit]
    (Φ : B ⥤ D) [L.PreservesZeroMorphisms] [(L ⋙ Φ).PreservesZeroMorphisms] :
    Φ.PreservesZeroMorphisms where
  map_zero X Y := by
    have h1 : (0 : X ⟶ Y) =
        (asIso (adj.counit.app X)).inv ≫ L.map (0 : ι.obj X ⟶ ι.obj Y) ≫
          (asIso (adj.counit.app Y)).hom := by
      rw [L.map_zero]; simp
    have h2 : Φ.map (L.map (0 : ι.obj X ⟶ ι.obj Y)) = 0 := (L ⋙ Φ).map_zero _ _
    rw [h1, Φ.map_comp, Φ.map_comp, h2, zero_comp, comp_zero]

end CategoryTheory.Limits

namespace DCAG.SheafOfModules.TensorLocalProperties

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The identity of a sheaf of commutative rings is a locally injective map to its own
associated sheaf of rings. -/
instance isLocallyInjective_associatedRingMap_id (O : Sheaf J CommRingCat.{w}) :
    Presheaf.IsLocallyInjective J (CategoryTheory.Sheaf.toRingCatMap J (𝟙 O.obj)) := by
  change Presheaf.IsLocallyInjective J (𝟙 (O.obj ⋙ forget₂ CommRingCat RingCat))
  infer_instance

/-- The identity of a sheaf of commutative rings is a locally surjective map to its own
associated sheaf of rings. -/
instance isLocallySurjective_associatedRingMap_id (O : Sheaf J CommRingCat.{w}) :
    Presheaf.IsLocallySurjective J (CategoryTheory.Sheaf.toRingCatMap J (𝟙 O.obj)) := by
  change Presheaf.IsLocallySurjective J (𝟙 (O.obj ⋙ forget₂ CommRingCat RingCat))
  infer_instance

variable (J) (O : Sheaf J CommRingCat.{w})

/-- Sheafification of presheaves of modules along the identity of the structure sheaf is a left
adjoint, so it preserves colimits and zero morphisms. -/
noncomputable instance isLeftAdjoint_moduleSheafification :
    (_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).IsLeftAdjoint :=
  ⟨_, ⟨PresheafOfModules.sheafificationAdjunction.{w, v, w, u}
    (CategoryTheory.Sheaf.toRingCatMap J (𝟙 O.obj))⟩⟩

/-- The tensor product `F ⊗ -` of sheaves of modules with a fixed left factor. -/
@[ega "0 4.1.5" "partial"]
noncomputable def tensorSheafRight (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf
    O)) :
    SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O) ⥤
      SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O) :=
  (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).obj F

/-- The tensor product `- ⊗ G` of sheaves of modules with a fixed right factor. -/
@[ega "0 4.1.5" "partial"]
noncomputable def tensorSheafLeft (G : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf
    O)) :
    SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O) ⥤
      SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O) :=
  (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).flip.obj G

/-- Tensoring with a sheaf `F` presented as the associated sheaf of a presheaf of modules `P`,
after sheafification, is the objectwise tensor product with `P` followed by sheafification.
This is the form in which Stacks 0GMW makes the tensor product of sheaves of modules a functor
that preserves colimits. -/
noncomputable def sheafifyTensorRightIso
    (P : PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}))
    {F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)}
    (ε : (_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).obj P ≅ F) :
    _root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj) ⋙ tensorSheafRight J O F ≅
      tensorLeft P ⋙ _root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj) :=
  NatIso.ofComponents
    (fun Q => ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).mapIso ε.symm).app
        ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).obj Q) ≪≫
      (_root_.PresheafOfModules.sheafificationTensorIso J (𝟙 O.obj)).app (P, Q))
    (fun {Q Q'} f => by
      have hnat := (_root_.PresheafOfModules.sheafificationTensorIso J (𝟙 O.obj)).hom.naturality
        (show ((P, Q) : PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}) ×
            PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w})) ⟶ (P, Q') from
          (𝟙 P, f))
      change (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).map
          ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).map (𝟙 P))).app _ ≫
            ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).obj
              ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).obj P)).map
                ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).map f)) ≫ _ =
        _ ≫ (_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).map
          (((PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O.obj).map (𝟙 P)).app Q ≫
            ((PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O.obj).obj P).map f) at hnat
      rw [(_root_.PresheafOfModules.moduleSheafification.{v, u, w, w} J (𝟙 O.obj)).map_id P,
        (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O.obj).map_id P, NatTrans.id_app,
        Category.id_comp] at hnat
      have hnat' := (congrArg (· ≫
          (_root_.PresheafOfModules.sheafificationTensorIso J (𝟙 O.obj)).hom.app (P, Q'))
        ((congrArg (fun φ => NatTrans.app φ
            ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).obj Q) ≫
              ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).obj
                ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).obj P)).map
                  ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).map f))
          ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).map_id
            ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).obj P))).trans
          (Category.id_comp _))).symm.trans hnat
      change ((DCAG.SheafOfModules.Tensor.sheafTensor O).obj F).map
          ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).map f) ≫
            (((DCAG.SheafOfModules.Tensor.sheafTensor O).map ε.inv).app _ ≫ _) =
        (((DCAG.SheafOfModules.Tensor.sheafTensor O).map ε.inv).app _ ≫ _) ≫ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _)
          (((DCAG.SheafOfModules.Tensor.sheafTensor O).map ε.inv).naturality
            ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).map f))).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (((DCAG.SheafOfModules.Tensor.sheafTensor O).map ε.inv).app _ ≫ ·)
            hnat').trans (Category.assoc _ _ _).symm))))

/-- The mirror image of `sheafifyTensorRightIso` for a fixed right factor. -/
noncomputable def sheafifyTensorLeftIso
    (P : PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}))
    {G : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)}
    (ε : (_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).obj P ≅ G) :
    _root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj) ⋙ tensorSheafLeft J O G ≅
      tensorRight P ⋙ _root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj) :=
  NatIso.ofComponents
    (fun Q => ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).obj
        ((_root_.PresheafOfModules.moduleSheafification J (𝟙
        O.obj)).obj Q)).mapIso ε.symm ≪≫
      (_root_.PresheafOfModules.sheafificationTensorIso J (𝟙 O.obj)).app (Q, P))
    (fun {Q Q'} f => by
      have hnat := (_root_.PresheafOfModules.sheafificationTensorIso J (𝟙 O.obj)).hom.naturality
        (show ((Q, P) : PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}) ×
            PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w})) ⟶ (Q', P) from
          (f, 𝟙 P))
      change (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).map
          ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).map f)).app _ ≫
            ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).obj
              ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).obj Q')).map
                ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).map (𝟙 P))) ≫ _ =
        _ ≫ (_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).map
          (((PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O.obj).map f).app P ≫
            ((PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O.obj).obj Q').map (𝟙 P)) at hnat
      rw [(_root_.PresheafOfModules.moduleSheafification.{v, u, w, w} J (𝟙 O.obj)).map_id P,
        ((PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O.obj).obj Q').map_id P,
        Category.comp_id] at hnat
      have hnat' := (congrArg (· ≫
          (_root_.PresheafOfModules.sheafificationTensorIso J (𝟙 O.obj)).hom.app (Q', P))
        ((congrArg (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).map
            ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).map f)).app
              ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).obj P) ≫ ·)
          (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).obj
            ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).obj Q')).map_id
              ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).obj P))).trans
          (Category.comp_id _))).symm.trans hnat
      change ((DCAG.SheafOfModules.Tensor.sheafTensor O).map
          ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).map f)).app G ≫
            (((DCAG.SheafOfModules.Tensor.sheafTensor O).obj _).map ε.inv ≫ _) =
        (((DCAG.SheafOfModules.Tensor.sheafTensor O).obj _).map ε.inv ≫ _) ≫ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _)
          (((DCAG.SheafOfModules.Tensor.sheafTensor O).map
            ((_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).map f)).naturality
              ε.inv).symm).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (((DCAG.SheafOfModules.Tensor.sheafTensor O).obj _).map ε.inv ≫ ·)
            hnat').trans (Category.assoc _ _ _).symm))))

/-- The sheafification unit of a module sheaf, read as an isomorphism from the sheafification
of its underlying presheaf of modules. -/
noncomputable def counitIsoOfSheaf
    (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    (_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj)).obj
      ((SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf O) ⋙
        PresheafOfModules.restrictScalars (CategoryTheory.Sheaf.toRingCatMap J (𝟙 O.obj))).obj F) ≅
            F :=
  (asIso (PresheafOfModules.sheafificationAdjunction.{w, v, w, u}
    (CategoryTheory.Sheaf.toRingCatMap J (𝟙 O.obj))).counit).app F

/-- **The tensor product of sheaves of modules is right exact in its second variable**, and
indeed preserves all colimits there. -/
@[ega "0 4.1.5" "partial, tensor product"]
noncomputable instance preservesColimits_tensorSheafRight
    (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    PreservesColimitsOfSize.{w, w} (tensorSheafRight J O F) :=
  DCAG.SheafOfModules.TensorColimits.tensorLeft_preservesColimits J O F

/-- **The tensor product of sheaves of modules is right exact in its first variable**, and
indeed preserves all colimits there. -/
@[ega "0 4.1.5" "partial, tensor product"]
noncomputable instance preservesColimits_tensorSheafLeft
    (G : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    PreservesColimitsOfSize.{w, w} (tensorSheafLeft J O G) :=
  DCAG.SheafOfModules.TensorRaised.tensorRightRaised_preservesColimits.{u, v, w, w} O G

/-- The objectwise tensor product with a presheaf of modules preserves zero morphisms. -/
noncomputable instance preservesZeroMorphisms_tensorLeft
    (P : PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w})) :
    (tensorLeft P).PreservesZeroMorphisms := by
  have : PreservesColimitsOfSize.{0, 0} (tensorLeft P) :=
    preservesColimitsOfSize_shrink.{0, w, 0, w} _
  infer_instance

/-- The objectwise tensor product with a presheaf of modules preserves zero morphisms. -/
noncomputable instance preservesZeroMorphisms_tensorRight
    (P : PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w})) :
    (tensorRight P).PreservesZeroMorphisms := by
  have : PreservesColimitsOfSize.{0, 0} (tensorRight P) :=
    preservesColimitsOfSize_shrink.{0, w, 0, w} _
  infer_instance

/-- Tensoring sheaves of modules with a fixed left factor preserves zero morphisms. -/
noncomputable instance preservesZeroMorphisms_tensorSheafRight
    (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    (tensorSheafRight J O F).PreservesZeroMorphisms := by
  have h : (_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj) ⋙ tensorSheafRight J O
      F).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_iso
      (F₁ := tensorLeft ((SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf O) ⋙
          PresheafOfModules.restrictScalars
            (CategoryTheory.Sheaf.toRingCatMap J (𝟙 O.obj))).obj F) ⋙
        _root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj))
      (sheafifyTensorRightIso J O _ (counitIsoOfSheaf J O F)).symm
  exact preservesZeroMorphisms_of_isIso_counit
    (PresheafOfModules.sheafificationAdjunction.{w, v, w, u}
    (CategoryTheory.Sheaf.toRingCatMap J (𝟙 O.obj))) _

/-- Tensoring sheaves of modules with a fixed right factor preserves zero morphisms. -/
noncomputable instance preservesZeroMorphisms_tensorSheafLeft
    (G : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    (tensorSheafLeft J O G).PreservesZeroMorphisms := by
  have h : (_root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj) ⋙ tensorSheafLeft J O
      G).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_iso
      (F₁ := tensorRight ((SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf O) ⋙
          PresheafOfModules.restrictScalars
            (CategoryTheory.Sheaf.toRingCatMap J (𝟙 O.obj))).obj G) ⋙
        _root_.PresheafOfModules.moduleSheafification J (𝟙 O.obj))
      (sheafifyTensorLeftIso J O _ (counitIsoOfSheaf J O G)).symm
  exact preservesZeroMorphisms_of_isIso_counit
    (PresheafOfModules.sheafificationAdjunction.{w, v, w, u}
    (CategoryTheory.Sheaf.toRingCatMap J (𝟙 O.obj))) _

/-- Tensoring with a fixed left factor preserves the colimit of a parallel pair, which is the
shape of a cokernel. -/
noncomputable instance preservesColimit_parallelPair_tensorSheafRight
    (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O))
    {X Y : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)} (f g : X ⟶ Y) :
    PreservesColimit (parallelPair f g) (tensorSheafRight J O F) := by
  have : PreservesColimitsOfSize.{0, 0} (tensorSheafRight J O F) :=
    preservesColimitsOfSize_shrink.{0, w, 0, w} _
  infer_instance

/-- Tensoring with a fixed right factor preserves the colimit of a parallel pair, which is the
shape of a cokernel. -/
noncomputable instance preservesColimit_parallelPair_tensorSheafLeft
    (G : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O))
    {X Y : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)} (f g : X ⟶ Y) :
    PreservesColimit (parallelPair f g) (tensorSheafLeft J O G) := by
  have : PreservesColimitsOfSize.{0, 0} (tensorSheafLeft J O G) :=
    preservesColimitsOfSize_shrink.{0, w, 0, w} _
  infer_instance

end DCAG.SheafOfModules.TensorLocalProperties

end
