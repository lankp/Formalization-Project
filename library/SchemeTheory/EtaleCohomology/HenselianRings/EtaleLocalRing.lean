/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/HenselianRings/EtaleLocalRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Preliminaries.CommutativeAlgebra.Etale.FinitelyPresentable
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.AugmentedEtale
public import Preliminaries.MoreOnAlgebra.EtaleCohomology.HenselianRings.HenselizationTower
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.EtaleCohomology.GaloisActionStalks.Basic
public import SchemeTheory.EtaleCohomology.GeometricPointFiber
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Homology.AlternatingConst
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.Algebra.Order.Star.Int
import Mathlib.AlgebraicTopology.DoldKan.PInfty
import Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.EpiMono
import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne
import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.Pseudoelements
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Functor.Derived.Adjunction
import Mathlib.CategoryTheory.Generator.Presheaf
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.CategoryTheory.Sites.Adjunction
import Mathlib.CategoryTheory.Sites.CartesianMonoidal
import Mathlib.CategoryTheory.Sites.CoversTop.Over
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.Point.Presheaf
import Mathlib.Tactic.ENatToNat
import Preliminaries.Categories.Abelian.Projective.ResolutionLift
import Preliminaries.Categories.Abelian.RightDerivedPostcompose
import Preliminaries.CommutativeAlgebra.Category.CommAlgCat.FilteredColimits
import Preliminaries.CommutativeAlgebra.Kaehler.BaseChange
import Preliminaries.CommutativeAlgebra.Tor.TorOneBaseChange
import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
import Preliminaries.DerivedCategories.DistinguishedOfIso
import Preliminaries.DerivedCategories.Elementary
import Preliminaries.DerivedCategories.Embedding.ExtendMap
import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
import Preliminaries.DerivedCategories.MapTotalComplex
import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.BoundedAbove
import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.KProjective
import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable
import Preliminaries.HomologicalAlgebra.Homology.TotalComplexFlip
import Preliminaries.HomologicalAlgebra.Homology.TotalComplexHomotopy
import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
import Preliminaries.ModulesOnSites.RingedToposHom
import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
import Preliminaries.ModulesOnSites.Sheaf.PullbackContinuousUnivLE
import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
import Preliminaries.ModulesOnSites.Sheaf.PushforwardRightExact
import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingForget
import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageComposition
import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
import Preliminaries.MoreOnAlgebra.DerivedIndexing.Extend
import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction
import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTotalComp
import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorUniverse
import Preliminaries.MoreOnAlgebra.Tor.Flat
import Preliminaries.MoreOnAlgebra.Tor.IndependenceBaseChange
import Preliminaries.SetTheory.FiniteType
import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs

/-!
# The étale local ring at a geometric point

The stalk of the étale structure sheaf at a geometric point is the strict henselization of the local
ring at the image of the point.

## Main definitions

* `AlgebraicGeometry.structureSheafStalkFromLocalRing`: the map from the local ring to the stalk.
* `AlgebraicGeometry.structureSheafStalkToGeometricField`: the map from the stalk to the field of
  the geometric point.
* `AlgebraicGeometry.strictHenselizationEquivEtaleStalk`: the isomorphism with the strict
  henselization.

## Main results

* `AlgebraicGeometry.structureSheafStalkFromLocalRing_germ`,
  `AlgebraicGeometry.structureSheafStalkToGeometricField_ι`: the two maps on germs.

## References

* [Stacks Project, Tag 04HX](https://stacks.math.columbia.edu/tag/04HX)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite IsLocalRing

universe u

open scoped TensorProduct

namespace AlgebraicGeometry

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (s : GeometricPoint S)

/-- An open neighbourhood `U` of the image of a geometric point, as an étale neighbourhood of the
geometric point. -/
noncomputable def zariskiNeighborhood
    (x : S) (hx : s.hom (closedPoint s.residueField) = x)
    (U : TopologicalSpace.OpenNhds x) :
    (geometricPointFiber B S hS s).Elements := by
  let hU : B.Contains (Scheme.Opens.toScheme (X := S) U.1) :=
    (Scheme.size_le_of_mono_locallyOfFinitePresentation
      (Scheme.Opens.ι (X := S) U.1)).trans_lt hS
  let V : SmallEtale B S hS :=
    ⟨Over.mk (ObjectProperty.homMk (Scheme.Opens.ι (X := S) U.1) :
      B.obj (Scheme.Opens.toScheme (X := S) U.1) hU ⟶ B.obj S hS), by
        change Etale (Scheme.Opens.ι (X := S) U.1)
        infer_instance⟩
  let p : s.source ⟶ Scheme.Opens.toScheme (X := S) U.1 :=
    IsOpenImmersion.lift (Scheme.Opens.ι (X := S) U.1) s.hom (by
    rintro _ ⟨a, rfl⟩
    obtain rfl : a = closedPoint s.residueField := Subsingleton.elim _ _
    change s.hom (closedPoint s.residueField) ∈
      Set.range (Scheme.Opens.ι (X := S) U.1).base
    exact ⟨⟨x, U.2⟩, hx.symm⟩)
  refine (geometricPointFiber B S hS s).elementsMk V ⟨p, ?_⟩
  change p ≫ Scheme.Opens.ι (X := S) U.1 = s.hom
  exact IsOpenImmersion.lift_fac (Scheme.Opens.ι (X := S) U.1) s.hom _

/-- The morphism of étale neighbourhoods that an inclusion of open neighbourhoods defines. -/
noncomputable def zariskiNeighborhoodMap
    (x : S) (hx : s.hom (closedPoint s.residueField) = x)
    {U V : TopologicalSpace.OpenNhds x} (i : U ⟶ V) :
    zariskiNeighborhood B S hS s x hx U ⟶ zariskiNeighborhood B S hS s x hx V := by
  have hle : U.1 ≤ V.1 := (TopologicalSpace.OpenNhds.le_def U V).mp i.le
  let f : Scheme.Opens.toScheme (X := S) U.1 ⟶ Scheme.Opens.toScheme (X := S) V.1 :=
    S.homOfLE hle
  have hf : f ≫ Scheme.Opens.ι (X := S) V.1 = Scheme.Opens.ι (X := S) U.1 :=
    Scheme.homOfLE_ι S hle
  let fOver : (zariskiNeighborhood B S hS s x hx U).obj.obj ⟶
      (zariskiNeighborhood B S hS s x hx V).obj.obj :=
    Over.homMk (ObjectProperty.homMk f) (ObjectProperty.hom_ext _ hf)
  let fSmall := ObjectProperty.homMk fOver
  refine Functor.Elements.homMk fSmall ?_
  dsimp [geometricPointFiber, zariskiNeighborhood]
  apply Subtype.ext
  change (IsOpenImmersion.lift (Scheme.Opens.ι (X := S) U.1) s.hom _ ≫ f) =
    IsOpenImmersion.lift (Scheme.Opens.ι (X := S) V.1) s.hom _
  apply (cancel_mono (Scheme.Opens.ι (X := S) V.1)).1
  rw [Category.assoc, hf, IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac]

/-- Restriction from `U` to `V` is the pullback of functions along the inclusion of open subschemes
`V ⟶ U`. -/
theorem opens_topIso_homOfLE (S : Scheme.{u})
    {U V : S.Opens} (h : V ≤ U) :
    S.presheaf.map (homOfLE h).op ≫ V.topIso.inv =
      U.topIso.inv ≫ (S.homOfLE h).appTop := by
  have hn := (Scheme.restrictFunctorΓ (X := S)).hom.naturality (homOfLE h).op
  change (S.homOfLE h).appTop ≫ V.topIso.hom =
    U.topIso.hom ≫ S.presheaf.map (homOfLE h).op at hn
  rw [Iso.comp_inv_eq, Category.assoc, hn, Iso.inv_hom_id_assoc]

/-- The étale germs of the sections of `𝒪_S` over open neighbourhoods of the image of a geometric
point, as a cocone. -/
noncomputable def zariskiGermCocone :
    Cocone (((TopologicalSpace.OpenNhds.inclusion
      (s.hom (closedPoint s.residueField))).op ⋙ S.presheaf) ⋙
        forget₂ CommRingCat RingCat) where
  pt := etaleStalk B S hS s (SmallEtale.structureSheaf B S hS).obj
  ι :=
    { app := fun V ↦ (forget₂ CommRingCat RingCat).map (Scheme.Opens.topIso V.unop.1).inv ≫
        colimit.ι ((Functor.Elements.π (geometricPointFiber B S hS s)).op ⋙
          (SmallEtale.structureSheaf B S hS).obj)
          (op (zariskiNeighborhood B S hS s _ rfl V.unop))
      naturality := fun V W f ↦ by
        let Q := forget₂ CommRingCat RingCat
        have h := (Q.map_comp _ _).symm.trans ((congrArg Q.map (opens_topIso_homOfLE S
          ((TopologicalSpace.OpenNhds.le_def W.unop V.unop).mp f.unop.le))).trans (Q.map_comp _ _))
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
          ((Category.assoc _ _ _).trans ?_))
        exact (congrArg (Q.map (Scheme.Opens.topIso V.unop.1).inv ≫ ·) (colimit.w
          ((Functor.Elements.π (geometricPointFiber B S hS s)).op ⋙
            (SmallEtale.structureSheaf B S hS).obj)
          (zariskiNeighborhoodMap B S hS s _ rfl f.unop).op)).trans (Category.comp_id _).symm }

/-- The map from the local ring of `S` at the image of a geometric point to the stalk of the étale
structure sheaf. -/
@[stacks 04HX "the ordinary-to-étale germ map"]
noncomputable def structureSheafStalkFromLocalRing :
    S.presheaf.stalk (s.hom (closedPoint s.residueField)) →+*
      ↥(etaleStalk B S hS s
        (SmallEtale.structureSheaf B S hS).obj) := by
  let D₀ := (TopologicalSpace.OpenNhds.inclusion
    (s.hom (closedPoint s.residueField))).op ⋙ S.presheaf
  let Q := forget₂ CommRingCat RingCat
  change ↑(Q.obj (S.presheaf.stalk (s.hom (closedPoint s.residueField)))) →+*
    ↑(etaleStalk B S hS s (SmallEtale.structureSheaf B S hS).obj)
  exact ((isColimitOfPreserves Q (colimit.isColimit D₀)).desc
    (zariskiGermCocone B S hS s)).hom

/-- `structureSheafStalkFromLocalRing` maps the germ of a section over an open `U` to its germ on
the étale neighbourhood `U`. -/
theorem structureSheafStalkFromLocalRing_open_germ (U : S.Opens)
    (hx : s.hom (closedPoint s.residueField) ∈ U)
    (a : Γ(S, U)) :
    structureSheafStalkFromLocalRing B S hS s
      (S.presheaf.germ U (s.hom (closedPoint s.residueField)) hx a) =
        (colimit.ι
          ((Functor.Elements.π (geometricPointFiber B S hS s)).op ⋙
            (SmallEtale.structureSheaf B S hS).obj)
          (Opposite.op (zariskiNeighborhood B S hS s
            (s.hom (closedPoint s.residueField)) rfl ⟨U, hx⟩))).hom
          ((Scheme.Opens.topIso (X := S) U).inv a) := by
  let D₀ := (TopologicalSpace.OpenNhds.inclusion
    (s.hom (closedPoint s.residueField))).op ⋙ S.presheaf
  let Q := forget₂ CommRingCat RingCat
  let c := zariskiGermCocone B S hS s
  let hc := isColimitOfPreserves Q (colimit.isColimit D₀)
  change (hc.desc c).hom ((Q.map
    (colimit.ι D₀ (Opposite.op ⟨U, hx⟩))).hom a) =
      (c.ι.app (Opposite.op ⟨U, hx⟩)).hom a
  exact ConcreteCategory.congr_hom (hc.fac c (Opposite.op ⟨U, hx⟩)) a

/-- The values of functions on étale neighbourhoods at a geometric point, as a cocone. -/
noncomputable def geometricFieldCocone :
    Cocone ((Functor.Elements.π (geometricPointFiber B S hS s)).op ⋙
      (SmallEtale.structureSheaf B S hS).obj) where
  pt := RingCat.of s.residueField
  ι := {
    app := fun U ↦ RingCat.ofHom
      (((U.unop.2.1).appTop ≫ (Scheme.ΓSpecIso (.of s.residueField)).hom).hom)
    naturality := by
      intro U V f
      dsimp [SmallEtale.structureSheaf_obj,
        DCAG.Sites.structurePresheaf, Functor.Elements.π]
      apply RingCat.hom_ext
      ext a
      let g : (SmallEtale.toScheme B S hS).obj V.unop.1 ⟶
          (SmallEtale.toScheme B S hS).obj U.unop.1 :=
        Over.Hom.left ((Over.post B.inclusion).map f.unop.1.hom)
      change (Scheme.ΓSpecIso (.of s.residueField)).hom.hom
          ((g.appTop ≫ (V.unop.2.1).appTop) a) =
        (Scheme.ΓSpecIso (.of s.residueField)).hom.hom ((U.unop.2.1).appTop a)
      have hp : V.unop.2.1 ≫ g = U.unop.2.1 := by
        simpa [geometricPointFiber, g] using congrArg Subtype.val f.unop.2
      rw [← Scheme.Hom.comp_appTop, hp] }

/-- The value at the geometric point `s`, as a map from the stalk of the étale structure sheaf to
the field of `s`. -/
@[stacks 04HX "the geometric evaluation map"]
noncomputable def structureSheafStalkToGeometricField :
    ↥(etaleStalk B S hS s
      (SmallEtale.structureSheaf B S hS).obj) →+* s.residueField :=
  (colimit.desc _ (geometricFieldCocone B S hS s)).hom

/-- The field of a geometric point is an algebra over the residue field at its image. -/
noncomputable instance geometricResidueAlgebra
    (S : Scheme.{u}) (s : GeometricPoint S) :
    Algebra (ResidueField (S.presheaf.stalk (s.hom (closedPoint s.residueField))))
      s.residueField :=
  (S.descResidueField (Scheme.stalkClosedPointTo s.hom)).hom.toAlgebra

/-- A function on an étale neighbourhood and its pullback to another one have the same germ. -/
private lemma colimit_ι_etaleNeighborhoodHom
    (U V : (geometricPointFiber B S hS s).Elements)
    (f : (SmallEtale.toScheme B S hS).obj U.1 ⟶
      (SmallEtale.toScheme B S hS).obj V.1)
    (hf : f ≫ B.inclusion.map V.1.obj.hom = B.inclusion.map U.1.obj.hom)
    (hp : U.2.1 ≫ f = V.2.1)
    (a : Γ((SmallEtale.toScheme B S hS).obj V.1, ⊤)) :
    (colimit.ι ((Functor.Elements.π (geometricPointFiber B S hS s)).op ⋙
      (SmallEtale.structureSheaf B S hS).obj) (op U)).hom (f.appTop a) =
    (colimit.ι ((Functor.Elements.π (geometricPointFiber B S hS s)).op ⋙
      (SmallEtale.structureSheaf B S hS).obj) (op V)).hom a :=
  ConcreteCategory.congr_hom
    (colimit.w ((Functor.Elements.π (geometricPointFiber B S hS s)).op ⋙
      (SmallEtale.structureSheaf B S hS).obj)
      (etaleNeighborhoodHom B S hS s U V f hf hp).op) a

/-- An open subscheme of an étale neighbourhood that contains the lift of the geometric point, as an
étale neighbourhood. -/
private def openNeighborhood
    (U : (geometricPointFiber B S hS s).Elements)
    (W : ((SmallEtale.toScheme B S hS).obj U.1).Opens)
    (hx : U.2.1 (closedPoint s.residueField) ∈ W) :
    (geometricPointFiber B S hS s).Elements := by
  let f := B.inclusion.map U.1.obj.hom
  have : Etale f := U.1.property
  have hW : B.Contains W.toScheme :=
    (Scheme.size_le_of_mono_locallyOfFinitePresentation W.ι).trans_lt U.1.obj.left.property
  let q := IsOpenImmersion.lift W.ι U.2.1 (by
    rintro _ ⟨a, rfl⟩
    obtain rfl : a = closedPoint s.residueField := Subsingleton.elim _ _
    exact ⟨⟨_, hx⟩, rfl⟩)
  exact (geometricPointFiber B S hS s).elementsMk ⟨Over.mk (ObjectProperty.homMk (W.ι ≫ f) :
    B.obj W.toScheme hW ⟶ B.obj S hS), by
      change Etale (W.ι ≫ f)
      infer_instance⟩
    ⟨q, (Category.assoc q W.ι f).symm.trans
      ((congrArg (fun z ↦ z ≫ f) (IsOpenImmersion.lift_fac W.ι U.2.1 _)).trans U.2.2)⟩

/-- The lift of the geometric point to `openNeighborhood` is the given one. -/
private lemma openNeighborhood_point
    (U : (geometricPointFiber B S hS s).Elements)
    (W : ((SmallEtale.toScheme B S hS).obj U.1).Opens)
    (hx : U.2.1 (closedPoint s.residueField) ∈ W) :
    (openNeighborhood B S hS s U W hx).2.1 ≫ W.ι = U.2.1 := by
  change IsOpenImmersion.lift W.ι U.2.1 _ ≫ W.ι = U.2.1
  exact IsOpenImmersion.lift_fac W.ι U.2.1 _

/-- The pullback of functions along the inclusion of an open subscheme is restriction. -/
private lemma opens_ι_appTop (Y : Scheme.{u}) (W : Y.Opens) :
    W.ι.appTop = Y.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op ≫
      W.topIso.inv := by
  change Y.presheaf.map _ = Y.presheaf.map _ ≫ Y.presheaf.map _
  exact (congrArg Y.presheaf.map (Subsingleton.elim _ _)).trans (Y.presheaf.map_comp _ _)

/-- Let `Spec A ⟶ S` be an open immersion through which the geometric point factors. An étale
`A`-algebra `C` with an `A`-homomorphism to the field of the point is an étale neighbourhood `Spec
C`. -/
private def augmentedNeighborhood
    (A : Type u) [CommRing A] [Algebra A s.residueField]
    (j : Spec (.of A) ⟶ S) [IsOpenImmersion j]
    (hj : Spec.map (CommRingCat.ofHom (algebraMap A s.residueField)) ≫ j = s.hom)
    (C : CommAlgCat.AugmentedEtale A s.residueField) :
    (geometricPointFiber B S hS s).Elements := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap A C.left.obj)) ≫ j
  have : Etale (Spec.map (CommRingCat.ofHom (algebraMap A C.left.obj))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact (RingHom.etale_algebraMap).mpr inferInstance
  have hC : B.Contains (Spec (.of C.left.obj)) :=
    (Scheme.size_le_of_locallyOfFiniteType f).trans_lt hS
  refine (geometricPointFiber B S hS s).elementsMk ⟨Over.mk (ObjectProperty.homMk f :
    B.obj (Spec (.of C.left.obj)) hC ⟶ B.obj S hS), by
      change Etale f
      infer_instance⟩
    ⟨Spec.map (CommRingCat.ofHom C.hom.hom.toRingHom), ?_⟩
  change Spec.map (CommRingCat.ofHom C.hom.hom.toRingHom) ≫
    (Spec.map (CommRingCat.ofHom (algebraMap A C.left.obj)) ≫ j) = s.hom
  rw [← Category.assoc, ← Spec.map_comp]
  convert hj using 2
  exact congrArg Spec.map (CommRingCat.hom_ext C.hom.hom.comp_algebraMap)

/-- The functor `C ↦ Spec C` from étale `A`-algebras with a homomorphism to the field of the
geometric point to étale neighbourhoods. -/
private def augmentedNeighborhoodFunctor
    (A : Type u) [CommRing A] [Algebra A s.residueField]
    (j : Spec (.of A) ⟶ S) [IsOpenImmersion j]
    (hj : Spec.map (CommRingCat.ofHom (algebraMap A s.residueField)) ≫ j = s.hom) :
    (CommAlgCat.AugmentedEtale A s.residueField)ᵒᵖ ⥤
      (geometricPointFiber B S hS s).Elements where
  obj C := augmentedNeighborhood B S hS s A j hj C.unop
  map {C D} f := etaleNeighborhoodHom B S hS s _ _
    (Spec.map (CommRingCat.ofHom (CommAlgCat.AugmentedEtale.map f.unop).toRingHom))
    (by
      change Spec.map _ ≫ (Spec.map _ ≫ j) = Spec.map _ ≫ j
      rw [← Category.assoc, ← Spec.map_comp]
      congr 2
      exact CommRingCat.hom_ext (CommAlgCat.AugmentedEtale.map f.unop).comp_algebraMap)
    (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      apply congrArg Spec.map
      ext x
      exact CommAlgCat.AugmentedEtale.hom_map f.unop x)
  map_id C := by
    apply etaleNeighborhoodHom_ext
    simp only [etaleNeighborhoodHom]
    exact Spec.map_id _
  map_comp f g := by
    apply etaleNeighborhoodHom_ext
    change Spec.map (CommRingCat.ofHom
      (CommAlgCat.AugmentedEtale.map (g.unop ≫ f.unop)).toRingHom) =
      Spec.map (CommRingCat.ofHom (CommAlgCat.AugmentedEtale.map f.unop).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (CommAlgCat.AugmentedEtale.map g.unop).toRingHom)
    rw [CommAlgCat.AugmentedEtale.map_comp, ← Spec.map_comp]
    congr 1

/-- The functor `C ↦ Spec C` to étale neighbourhoods is full. -/
private theorem augmentedNeighborhoodFunctor_full
    (A : Type u) [CommRing A] [Algebra A s.residueField]
    (j : Spec (.of A) ⟶ S) [IsOpenImmersion j]
    (hj : Spec.map (CommRingCat.ofHom (algebraMap A s.residueField)) ≫ j = s.hom) :
    (augmentedNeighborhoodFunctor B S hS s A j hj).Full where
  map_surjective {C D} f := by
    let ff : Spec (.of C.unop.left.obj) ⟶ Spec (.of D.unop.left.obj) :=
      (SmallEtale.toScheme B S hS).map f.1
    have hf : ff ≫ Spec.map (CommRingCat.ofHom (algebraMap A D.unop.left.obj)) =
        Spec.map (CommRingCat.ofHom (algebraMap A C.unop.left.obj)) :=
      (cancel_mono j).1 <| (Category.assoc _ _ j).trans
        ((B.inclusion.map_comp _ _).symm.trans (congrArg B.inclusion.map (Over.w f.1.hom)))
    let g : D.unop.left.obj →ₐ[A] C.unop.left.obj :=
      { toRingHom := (Spec.preimage ff).hom
        commutes' := fun a ↦ by
          have h := congrArg Spec.preimage hf
          simp only [Spec.preimage_comp, Spec.preimage_map] at h
          exact ConcreteCategory.congr_hom h a }
    have hg : Spec.map (CommRingCat.ofHom g.toRingHom) = ff := Spec.map_preimage ff
    have hp : Spec.map (CommRingCat.ofHom C.unop.hom.hom.toRingHom) ≫ ff =
        Spec.map (CommRingCat.ofHom D.unop.hom.hom.toRingHom) :=
      congrArg Subtype.val f.2
    let t : D.unop ⟶ C.unop := CostructuredArrow.homMk
      (ObjectProperty.homMk (CommAlgCat.ofHom g)) (by
        have he : CommRingCat.ofHom g.toRingHom ≫
            CommRingCat.ofHom C.unop.hom.hom.toRingHom =
            CommRingCat.ofHom D.unop.hom.hom.toRingHom :=
          Spec.map_injective (by rwa [Spec.map_comp, hg])
        ext x
        exact ConcreteCategory.congr_hom he x)
    refine ⟨t.op, ?_⟩
    apply etaleNeighborhoodHom_ext
    exact hg

/-- The functor `C ↦ Spec C` to étale neighbourhoods is faithful. -/
private theorem augmentedNeighborhoodFunctor_faithful
    (A : Type u) [CommRing A] [Algebra A s.residueField]
    (j : Spec (.of A) ⟶ S) [IsOpenImmersion j]
    (hj : Spec.map (CommRingCat.ofHom (algebraMap A s.residueField)) ≫ j = s.hom) :
    (augmentedNeighborhoodFunctor B S hS s A j hj).Faithful where
  map_injective {C D} f g h := by
    have he := congrArg (fun k ↦ (SmallEtale.toScheme B S hS).map k.1) h
    have he' : CommAlgCat.AugmentedEtale.map f.unop =
        CommAlgCat.AugmentedEtale.map g.unop :=
      AlgHom.toRingHom_injective (CommRingCat.hom_ext_iff.mp (Spec.map_injective he))
    apply Quiver.Hom.unop_inj
    apply CostructuredArrow.hom_ext
    apply ObjectProperty.hom_ext
    exact CommAlgCat.hom_ext he'

/-- Every étale neighbourhood has a refinement by some `Spec C`. -/
private lemma exists_augmentedNeighborhood_refinement
    (A : Type u) [CommRing A] [Algebra A s.residueField]
    (j : Spec (.of A) ⟶ S) [IsOpenImmersion j]
    (hj : Spec.map (CommRingCat.ofHom (algebraMap A s.residueField)) ≫ j = s.hom)
    (U : (geometricPointFiber B S hS s).Elements) :
    ∃ C, Nonempty ((augmentedNeighborhoodFunctor B S hS s A j hj).obj C ⟶ U) := by
  let f : (SmallEtale.toScheme B S hS).obj U.1 ⟶ S := B.inclusion.map U.1.obj.hom
  have : Etale f := U.1.property
  obtain ⟨C, i, _, g, q, hg, hq, hqg⟩ :=
    Scheme.exists_affine_factorization j f U.2.1 _ (hj.trans U.2.2.symm)
  have : Etale (g ≫ j) := hg ▸ inferInstance
  have : Etale g := Etale.of_comp g j
  let : Algebra A C := (Spec.preimage g).hom.toAlgebra
  have hga : Spec.map (CommRingCat.ofHom (algebraMap A C)) = g := Spec.map_preimage g
  have : Algebra.Etale A C := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp (hga.symm ▸ inferInstance))
  let a : C →ₐ[A] s.residueField :=
    { toRingHom := (Spec.preimage q).hom
      commutes' := fun r ↦ by
        have he := congrArg Spec.preimage hqg
        simp only [Spec.preimage_comp, Spec.preimage_map] at he
        exact ConcreteCategory.congr_hom he r }
  let D : CommAlgCat.AugmentedEtale A s.residueField :=
    CostructuredArrow.mk (Y := ⟨CommAlgCat.of A C, inferInstance⟩) (CommAlgCat.ofHom a)
  exact ⟨op D, ⟨etaleNeighborhoodHom B S hS s _ U i ((congrArg (· ≫ j) hga).trans hg).symm
    ((congrArg (· ≫ i) (Spec.map_preimage q)).trans hq)⟩⟩

/-- The functor `C ↦ Spec C` to étale neighbourhoods is initial. -/
private theorem augmentedNeighborhoodFunctor_initial
    (A : Type u) [CommRing A] [Algebra A s.residueField]
    (j : Spec (.of A) ⟶ S) [IsOpenImmersion j]
    (hj : Spec.map (CommRingCat.ofHom (algebraMap A s.residueField)) ≫ j = s.hom) :
    (augmentedNeighborhoodFunctor B S hS s A j hj).Initial := by
  have := augmentedNeighborhoodFunctor_full B S hS s A j hj
  have := augmentedNeighborhoodFunctor_faithful B S hS s A j hj
  exact Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful _
    (exists_augmentedNeighborhood_refinement B S hS s A j hj)

/-- The ring of functions on `Spec C` is `C`, naturally in `C`. -/
private def augmentedNeighborhoodSectionsIso
    (A : Type u) [CommRing A] [Algebra A s.residueField]
    (j : Spec (.of A) ⟶ S) [IsOpenImmersion j]
    (hj : Spec.map (CommRingCat.ofHom (algebraMap A s.residueField)) ≫ j = s.hom) :
    (augmentedNeighborhoodFunctor B S hS s A j hj).rightOp ⋙
      ((Functor.Elements.π (geometricPointFiber B S hS s)).op ⋙
        (SmallEtale.structureSheaf B S hS).obj) ≅
    CommAlgCat.AugmentedEtale.forget A s.residueField ⋙
      forget₂ (CommAlgCat A) CommRingCat ⋙ forget₂ CommRingCat RingCat :=
  NatIso.ofComponents (fun C ↦ (forget₂ CommRingCat RingCat).mapIso
    (Scheme.ΓSpecIso (.of C.left.obj))) (by
      intro C D f
      exact congrArg (fun t ↦ (forget₂ CommRingCat RingCat).map t)
        (Scheme.ΓSpecIso_naturality
          (CommRingCat.ofHom (CommAlgCat.AugmentedEtale.map f).toRingHom)))

/-- The germ of a section at two equal points. -/
private lemma germ_transport (S : Scheme.{u}) (V : S.Opens)
    {x y : S} (h : x = y) (hy : y ∈ V) (a : Γ(S, V)) :
    (h.symm ▸ S.presheaf.germ V y hy a) =
      S.presheaf.germ V x (h.symm ▸ hy) a := by
  cases h
  rfl

/-- Let `f(W) ⊆ V` for opens `W ⊆ Y` and `V ⊆ S`. If the pullback of a function `b` on `V` agrees on
`W` with a function `a` on `Y`, then its pullback to the scheme `W` is the restriction of `a`. -/
private lemma resLE_appTop_topIso_inv {S Y : Scheme.{u}} (f : Y ⟶ S) {V : S.Opens} {W : Y.Opens}
    (e : W ≤ f ⁻¹ᵁ V) (b : Γ(S, V)) (a : Γ(Y, ⊤))
    (h : Y.presheaf.map (homOfLE e).op (f.app V b) = Y.presheaf.map (homOfLE le_top).op a) :
    (f.resLE V W e).appTop (V.topIso.inv b) = W.ι.appTop a := by
  have happ : (f.resLE V W e).appTop = V.topIso.hom ≫ f.appLE V W e ≫ W.topIso.inv := by
    simpa only [Scheme.Hom.appTop, Scheme.Hom.resLE_preimage,
      Scheme.Hom.preimage_top, Scheme.Opens.ι_image_top] using
      Scheme.Hom.resLE_app_top (f := f) (e := e)
  rw [happ, opens_ι_appTop]
  exact (congrArg (fun z ↦ W.topIso.inv (f.appLE V W e z))
    (ConcreteCategory.congr_hom V.topIso.inv_hom_id b)).trans (congrArg W.topIso.inv h)

/-- Let `f : U ⟶ S` be an étale neighbourhood with point `x`, and let `r` be an element of the local
ring of `S` at `f x`. If the image of `r` in `𝒪_{U, x}` is the germ of a function `a` on `U`, then
`structureSheafStalkFromLocalRing` maps `r` to the germ of `a`. -/
@[stacks 04HX "compatibility with ordinary germs"]
theorem structureSheafStalkFromLocalRing_germ
    (U : (geometricPointFiber B S hS s).Elementsᵒᵖ)
    (r : S.presheaf.stalk (s.hom (closedPoint s.residueField)))
    (a : Γ((SmallEtale.toScheme B S hS).obj U.unop.1, ⊤)) :
    let f : ((SmallEtale.toScheme B S hS).obj U.unop.1) ⟶ S :=
      B.inclusion.map U.unop.1.obj.hom
    let p := U.unop.2.1
    let x := p (closedPoint s.residueField)
    let h : f x = s.hom (closedPoint s.residueField) :=
      (Scheme.Hom.comp_apply p f (closedPoint s.residueField)).symm.trans
        (congrArg (fun q : s.source ⟶ S ↦ q (closedPoint s.residueField)) U.unop.2.2)
    (f.stalkMap x).hom (h.symm ▸ r) =
        ((SmallEtale.toScheme B S hS).obj U.unop.1).presheaf.germ
          ⊤ x trivial a →
      structureSheafStalkFromLocalRing B S hS s r = (colimit.ι
        ((Functor.Elements.π (geometricPointFiber B S hS s)).op ⋙
          (SmallEtale.structureSheaf B S hS).obj) U).hom a := by
  intro f p x hx ha
  let Y := (SmallEtale.toScheme B S hS).obj U.unop.1
  obtain ⟨V, hV, b, rfl⟩ := S.presheaf.exists_germ_eq r
  have hV' : f x ∈ V := hx.symm ▸ hV
  have hg : Y.presheaf.germ (f ⁻¹ᵁ V) x hV' (f.app V b) =
      Y.presheaf.germ ⊤ x trivial a := by
    rw [germ_transport S V hx hV b] at ha
    exact (Scheme.Hom.germ_stalkMap_apply f V x _ b).symm.trans ha
  obtain ⟨W, hW, iV, iTop, heq⟩ := Y.presheaf.germ_eq
    (U := f ⁻¹ᵁ V) (V := ⊤) x hV' trivial _ _ hg
  let N := openNeighborhood B S hS s U.unop W hW
  let Z := zariskiNeighborhood B S hS s (s.hom (closedPoint s.residueField)) rfl ⟨V, hV⟩
  have hNU : N.2.1 ≫ Scheme.Opens.ι (X := Y) W = p := openNeighborhood_point B S hS s U.unop W hW
  have hNZ : N.2.1 ≫ f.resLE V W iV.le = Z.2.1 := by
    refine (cancel_mono (Scheme.Opens.ι (X := S) V)).1 ?_
    refine (Category.assoc _ _ _).trans
      ((congrArg (fun z ↦ N.2.1 ≫ z) (Scheme.Hom.resLE_comp_ι f iV.le)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun z ↦ z ≫ f) hNU).trans (U.unop.2.2.trans Z.2.2.symm))))
  rw [structureSheafStalkFromLocalRing_open_germ, ← colimit_ι_etaleNeighborhoodHom B S hS s N Z
      (f.resLE V W iV.le) (Scheme.Hom.resLE_comp_ι f iV.le) hNZ
      ((Scheme.Opens.topIso (X := S) V).inv b),
    ← colimit_ι_etaleNeighborhoodHom B S hS s N U.unop (Scheme.Opens.ι (X := Y) W) rfl hNU a]
  exact congrArg _ (resLE_appTop_topIso_inv f iV.le b a heq)

/-- `structureSheafStalkToGeometricField` maps the germ of a function on an étale neighbourhood to
its value at the lift of the geometric point. -/
@[stacks 04HX "geometric evaluation of germs"]
theorem structureSheafStalkToGeometricField_ι
    (U : (geometricPointFiber B S hS s).Elementsᵒᵖ) :
    (structureSheafStalkToGeometricField B S hS s).comp ((colimit.ι
      ((Functor.Elements.π (geometricPointFiber B S hS s)).op ⋙
        (SmallEtale.structureSheaf B S hS).obj) U).hom) =
      ((U.unop.2.1).appTop ≫ (Scheme.ΓSpecIso (.of s.residueField)).hom).hom := by
  change ((colimit.desc _ (geometricFieldCocone B S hS s)).hom.comp (colimit.ι
    ((Functor.Elements.π (geometricPointFiber B S hS s)).op ⋙
      (SmallEtale.structureSheaf B S hS).obj) U).hom) =
    (((U.unop.2.1).appTop ≫ (Scheme.ΓSpecIso (.of s.residueField)).hom).hom)
  rw [← RingCat.hom_comp]
  exact congrArg RingCat.Hom.hom (colimit.ι_desc _ _)

/-- Let `C` be an étale `A`-algebra and `f : C ⟶ K` a homomorphism to a field, and let `A ⟶ k ⟶ K`
be homomorphisms with `k` a field. Then the elements of `f(C)` are separable over `k`. -/
private lemma etale_augmentation_isSeparable
    {A C k K : Type u} [CommRing A] [CommRing C] [Field k] [Field K]
    [Algebra A C] [Algebra.Etale A C] [Algebra A k] [Algebra A K]
    [Algebra k K] [IsScalarTower A k K] (f : C →ₐ[A] K) (x : C) :
    IsSeparable k (f x) := by
  let D := k ⊗[A] C
  let g : D →ₐ[k] K := AlgHom.liftEquiv A k C K f
  let p := RingHom.ker g
  have : p.IsPrime := RingHom.ker_isPrime g
  let t : D ⧸ p →ₐ[k] K := Ideal.Quotient.liftₐ p g (fun a ha ↦ ha)
  have ht : Function.Injective t := RingHom.kerLift_injective g.toRingHom
  have h := IsSeparable.map t ht (Algebra.IsSeparable.isSeparable k
    (Ideal.Quotient.mk p (Algebra.TensorProduct.includeRight x)))
  change IsSeparable k (g (1 ⊗ₜ[A] x)) at h
  exact (AlgHom.liftEquiv_tmul f 1 x).trans (one_smul k (f x)) ▸ h

/-- The stage `H j` of a presentation of an ind-étale `A`-algebra `H`, with the homomorphism to `K`
that `π : H ⟶ K` defines. -/
private def augmentedStage {A H K : Type u} [CommRing A] [CommRing H] [Field K]
    [Algebra A H] [Algebra A K] (π : H →ₐ[A] K) {J : Type u} [SmallCategory J]
    (P : ColimitPresentation J (CommAlgCat.of A H))
    (hP : ∀ j, CommAlgCat.etale.{u} A (P.diag.obj j))
    (j : J) : CommAlgCat.AugmentedEtale A K :=
  CostructuredArrow.mk (Y := ⟨P.diag.obj j, hP j⟩) (CommAlgCat.ofHom (π.comp (P.ι.app j).hom))

/-- An étale `A`-algebra `C ⟶ K` whose homomorphism to `K` lifts to `H` maps to a stage of `H`. -/
private lemma exists_hom_augmentedStage {A H K : Type u} [CommRing A] [CommRing H] [Field K]
    [Algebra A H] [Algebra A K] (π : H →ₐ[A] K) {J : Type u} [SmallCategory J] [IsFiltered J]
    (P : ColimitPresentation J (CommAlgCat.of A H))
    (hP : ∀ j, CommAlgCat.etale.{u} A (P.diag.obj j))
    (C : CommAlgCat.AugmentedEtale A K) (l : C.left.obj →ₐ[A] H) (hl : π.comp l = C.hom.hom) :
    ∃ (j : J) (a : C ⟶ augmentedStage π P hP j), a.left.hom ≫ P.ι.app j = CommAlgCat.ofHom l := by
  have : Algebra.Etale A C.left.obj := C.left.property
  have : IsFinitelyPresentable.{u} C.left.obj :=
    CommAlgCat.isFinitelyPresentable_of_etale C.left.obj
  obtain ⟨j, g, hg⟩ := IsFinitelyPresentable.exists_hom_of_isColimit P.isColimit
    (CommAlgCat.ofHom l)
  exact ⟨j, CostructuredArrow.homMk (ObjectProperty.homMk g) (CommAlgCat.hom_ext (AlgHom.ext
    fun x ↦ (congrArg π (ConcreteCategory.congr_hom hg x)).trans (AlgHom.congr_fun hl x))), hg⟩

/-- Let `H` be a filtered colimit of étale `A`-algebras with a homomorphism `π` to a field `K`, and
`l C : C ⟶ H` the unique lifts of the homomorphisms `C ⟶ K` from étale `A`-algebras. Then `H` is the
colimit of the `C`. -/
private lemma nonempty_isColimit_of_ind_etale
    {A H K : Type u} [CommRing A] [CommRing H] [Field K]
    [Algebra A H] [Algebra A K] (π : H →ₐ[A] K)
    (hind : (CommAlgCat.etale.{u} A).ind.{u} (CommAlgCat.of A H))
    (l : ∀ C : CommAlgCat.AugmentedEtale A K, C.left.obj →ₐ[A] H)
    (hl : ∀ C, π.comp (l C) = C.hom.hom)
    (hu : ∀ C (f : C.left.obj →ₐ[A] H), π.comp f = C.hom.hom → f = l C)
    (ι : (CommAlgCat.AugmentedEtale.forget A K ⋙
        forget₂ (CommAlgCat A) CommRingCat ⋙ forget₂ CommRingCat RingCat) ⟶
          (Functor.const _).obj (RingCat.of H))
    (hι : ∀ C, ι.app C = RingCat.ofHom (l C).toRingHom) : Nonempty (IsColimit (Cocone.mk _ ι)) := by
  obtain ⟨J, _, _, P, hP⟩ := hind
  let Q := forget₂ (CommAlgCat A) CommRingCat ⋙ forget₂ CommRingCat RingCat
  have : PreservesColimitsOfShape J (forget₂ (CommAlgCat A) CommRingCat) :=
    CommAlgCat.preservesColimitsOfShape_forget₂CommRingCat A J
  let hc := isColimitOfPreserves Q P.isColimit
  let m {i j : J} (f : i ⟶ j) : augmentedStage π P hP i ⟶ augmentedStage π P hP j :=
    CostructuredArrow.homMk (ObjectProperty.homMk (P.diag.map f)) (CommAlgCat.hom_ext
      (AlgHom.ext fun x ↦ congrArg π (ConcreteCategory.congr_hom (P.w f) x)))
  let d (s : Cocone (CommAlgCat.AugmentedEtale.forget A K ⋙ Q)) : Cocone (P.diag ⋙ Q) :=
    { pt := s.pt
      ι := { app j := s.ι.app (augmentedStage π P hP j), naturality i j f := s.w (m f) } }
  have hstage (j : J) : ι.app (augmentedStage π P hP j) = Q.map (P.ι.app j) :=
    (hι _).trans (RingCat.hom_ext (congrArg AlgHom.toRingHom
      (hu (augmentedStage π P hP j) (P.ι.app j).hom rfl).symm))
  refine ⟨{ desc s := hc.desc (d s), fac s C := ?_, uniq s f hf := hc.hom_ext fun j ↦ ?_ }⟩
  · obtain ⟨j, a, ha⟩ := exists_hom_augmentedStage π P hP C (l C) (hl C)
    have ha' : Q.map a.left.hom ≫ Q.map (P.ι.app j) = ι.app C :=
      (Q.map_comp _ _).symm.trans ((congrArg Q.map ha).trans (hι C).symm)
    exact (congrArg (· ≫ _) ha').symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (hc.fac (d s) j)).trans (s.w a)))
  · rw [hc.fac]
    exact (congrArg (· ≫ f) (hstage j)).symm.trans (hf _)

/-- Let `H` be a filtered colimit of étale `A`-algebras with a homomorphism `π` to a field `K`. If
every homomorphism `C ⟶ K` from an étale `A`-algebra lifts uniquely to `H`, then `H` is the colimit
of the étale `A`-algebras `C` with a homomorphism to `K`. -/
lemma exists_isColimit_augmentedEtale_of_ind_etale
    {A H K : Type u} [CommRing A] [CommRing H] [Field K]
    [Algebra A H] [Algebra A K] (π : H →ₐ[A] K)
    (hind : (CommAlgCat.etale.{u} A).ind.{u} (CommAlgCat.of A H))
    (hlift : ∀ C : CommAlgCat.AugmentedEtale A K,
      ∃! f : C.left.obj →ₐ[A] H, π.comp f = C.hom.hom) :
    ∃ ι : (CommAlgCat.AugmentedEtale.forget A K ⋙
        forget₂ (CommAlgCat A) CommRingCat ⋙ forget₂ CommRingCat RingCat) ⟶
          (Functor.const _).obj (RingCat.of H),
      (∀ C x, π ((ι.app C).hom x) = C.hom.hom x) ∧
      (∀ C a, (ι.app C).hom (algebraMap A C.left.obj a) = algebraMap A H a) ∧
      Nonempty (IsColimit (Cocone.mk _ ι)) := by
  choose l hl hu using hlift
  have hcomp {C D : CommAlgCat.AugmentedEtale A K} (f : C ⟶ D) :
      (l D).comp (CommAlgCat.AugmentedEtale.map f) = l C := by
    refine hu C _ (AlgHom.ext fun x ↦ ?_)
    exact (AlgHom.congr_fun (hl D) _).trans (CommAlgCat.AugmentedEtale.hom_map f x)
  let ι : (CommAlgCat.AugmentedEtale.forget A K ⋙
      forget₂ (CommAlgCat A) CommRingCat ⋙ forget₂ CommRingCat RingCat) ⟶
      (Functor.const _).obj (RingCat.of H) := {
    app C := RingCat.ofHom (l C).toRingHom
    naturality C D f := RingCat.hom_ext (congrArg AlgHom.toRingHom (hcomp f)) }
  exact ⟨ι, fun C ↦ AlgHom.congr_fun (hl C), fun C a ↦ (l C).commutes a,
    nonempty_isColimit_of_ind_etale π hind l hl hu ι fun _ ↦ rfl⟩

/-- Let `H` be a henselian local `A`-algebra whose residue field is the separable closure of `k` in
`K`. Then every homomorphism `C ⟶ K` from an étale `A`-algebra lifts uniquely to `H`. -/
theorem existsUnique_lift_augmentedEtale
    {A H k K : Type u} [CommRing A] [CommRing H] [HenselianLocalRing H]
    [Field k] [Field K] [Algebra A H] [Algebra A k] [Algebra A K]
    [Algebra k K] [IsScalarTower A k K]
    (e : separableClosure k K ≃+* ResidueField H)
    (π : H →ₐ[A] K)
    (hπ : ∀ x, π x = (e.symm (residue H x) : K))
    (C : CommAlgCat.AugmentedEtale A K) :
    ∃! f : C.left.obj →ₐ[A] H, π.comp f = C.hom.hom := by
  have : Algebra.Etale A C.left.obj := C.left.property
  let L := separableClosure k K
  let fL : C.left.obj →+* L := C.hom.hom.toRingHom.codRestrict L.toSubring
    (fun x ↦ mem_separableClosure_iff.mpr
      (etale_augmentation_isSeparable (C := C.left.obj) C.hom.hom x))
  let η : ResidueField H →+* K := L.subtype.comp e.symm.toRingHom
  let ρ : C.left.obj →ₐ[A] ResidueField H :=
    { toRingHom := e.toRingHom.comp fL
      commutes' a := by
        apply η.injective
        change (e.symm (e (fL (algebraMap A C.left.obj a))) : K) =
          (e.symm (algebraMap A (ResidueField H) a) : K)
        rw [e.symm_apply_apply]
        change C.hom.hom (algebraMap A C.left.obj a) = _
        calc
          _ = algebraMap A K a := C.hom.hom.commutes a
          _ = _ := by
            rw [IsScalarTower.algebraMap_apply A H (ResidueField H),
              ResidueField.algebraMap_eq, ← hπ, π.commutes] }
  obtain ⟨f, hf, hu⟩ := HenselianLocalRing.existsUnique_algHom_residue_of_etale ρ
  refine ⟨f, ?_, ?_⟩
  · ext x
    change π (f x) = C.hom.hom x
    rw [hπ, hf]
    exact congrArg Subtype.val (e.symm_apply_apply (fL x))
  · refine fun g hg ↦ hu g fun x ↦ η.injective ?_
    change (e.symm (residue H (g x)) : K) = (e.symm (e (fL x)) : K)
    rw [e.symm_apply_apply, ← hπ]
    exact AlgHom.congr_fun hg x

/-- The value at the geometric point of the germ of `x ∈ C` on the étale neighbourhood `Spec C`. -/
private lemma structureSheafStalkToGeometricField_augmentedNeighborhood
    (A : Type u) [CommRing A] [Algebra A s.residueField]
    (j : Spec (.of A) ⟶ S) [IsOpenImmersion j]
    (hj : Spec.map (CommRingCat.ofHom (algebraMap A s.residueField)) ≫ j = s.hom)
    (C : CommAlgCat.AugmentedEtale A s.residueField) (x : C.left.obj) :
    structureSheafStalkToGeometricField B S hS s
      ((colimit.ι ((Functor.Elements.π (geometricPointFiber B S hS s)).op ⋙
        (SmallEtale.structureSheaf B S hS).obj)
        (op (augmentedNeighborhood B S hS s A j hj C))).hom
          ((Scheme.ΓSpecIso (.of C.left.obj)).inv x)) = C.hom.hom x := by
  refine (RingHom.congr_fun (structureSheafStalkToGeometricField_ι B S hS s
    (op (augmentedNeighborhood B S hS s A j hj C))) _).trans ?_
  change ((Spec.map (CommRingCat.ofHom C.hom.hom.toRingHom)).appTop ≫
    (Scheme.ΓSpecIso (.of s.residueField)).hom) ((Scheme.ΓSpecIso (.of C.left.obj)).inv x) = _
  rw [Scheme.ΓSpecIso_naturality]
  simp

/-- Under the assumptions of `exists_isColimit_augmentedEtale_of_ind_etale`, for the field `K` of a
geometric point that factors through an open immersion `Spec A ⟶ S`, the ring `H` is the stalk of
the étale structure sheaf. -/
private theorem exists_stalk_equiv_of_augmentedEtale
    (A H : Type u) [CommRing A] [CommRing H] [Algebra A H] [Algebra A s.residueField]
    (j : Spec (.of A) ⟶ S) [IsOpenImmersion j]
    (hj : Spec.map (CommRingCat.ofHom (algebraMap A s.residueField)) ≫ j = s.hom)
    (π : H →ₐ[A] s.residueField)
    (hind : (CommAlgCat.etale.{u} A).ind.{u} (CommAlgCat.of A H))
    (hlift : ∀ C : CommAlgCat.AugmentedEtale A s.residueField,
      ∃! f : C.left.obj →ₐ[A] H, π.comp f = C.hom.hom) :
    ∃ e : H ≃+* ↥(etaleStalk B S hS s
        (SmallEtale.structureSheaf B S hS).obj),
      (∀ (C : CommAlgCat.AugmentedEtale A s.residueField) a, e (algebraMap A H a) =
        (colimit.ι ((Functor.Elements.π (geometricPointFiber B S hS s)).op ⋙
          (SmallEtale.structureSheaf B S hS).obj)
          (op (augmentedNeighborhood B S hS s A j hj C))).hom
            ((Scheme.ΓSpecIso (.of C.left.obj)).inv (algebraMap A C.left.obj a))) ∧
      (∀ x, structureSheafStalkToGeometricField B S hS s (e x) = π x) := by
  obtain ⟨ι, hι, hbase, ⟨hc⟩⟩ := exists_isColimit_augmentedEtale_of_ind_etale π hind hlift
  let F := (Functor.Elements.π (geometricPointFiber B S hS s)).op ⋙
    (SmallEtale.structureSheaf B S hS).obj
  let G := augmentedNeighborhoodFunctor B S hS s A j hj
  have : G.Initial := augmentedNeighborhoodFunctor_initial B S hS s A j hj
  let α := augmentedNeighborhoodSectionsIso B S hS s A j hj
  let hc' : IsColimit ((Cocone.precompose α.hom).obj (Cocone.mk _ ι)) :=
    (IsColimit.precomposeHomEquiv α _).symm hc
  let hd : IsColimit ((colimit.cocone F).whisker G.rightOp) :=
    (Functor.Final.isColimitWhiskerEquiv G.rightOp _).symm (colimit.isColimit F)
  let i := hc'.coconePointUniqueUpToIso hd
  have he (C : CommAlgCat.AugmentedEtale A s.residueField) (x : C.left.obj) :
      i.hom ((ι.app C).hom x) = (colimit.ι F (op (augmentedNeighborhood B S hS s A j hj C))).hom
        ((Scheme.ΓSpecIso (.of C.left.obj)).inv x) :=
    (congrArg (fun y ↦ i.hom ((ι.app C).hom y)) (Iso.inv_hom_id_apply
      (Scheme.ΓSpecIso (.of C.left.obj)) x)).symm.trans (ConcreteCategory.congr_hom
        (hc'.comp_coconePointUniqueUpToIso_hom hd C) ((Scheme.ΓSpecIso (.of C.left.obj)).inv x))
  refine ⟨i.ringCatIsoToRingEquiv, fun C a ↦ (congrArg i.hom (hbase C a)).symm.trans (he C _), ?_⟩
  have hmaps : i.hom ≫ RingCat.ofHom (structureSheafStalkToGeometricField B S hS s) =
      RingCat.ofHom π.toRingHom := hc.hom_ext fun C ↦ RingCat.hom_ext (RingHom.ext fun x ↦
    (congrArg (structureSheafStalkToGeometricField B S hS s) (he C x)).trans
      ((structureSheafStalkToGeometricField_augmentedNeighborhood B S hS s A j hj C x).trans
        (hι C x).symm))
  exact ConcreteCategory.congr_hom hmaps

/-- The homomorphism from a local `R`-algebra `H`, whose residue field is the separable closure of
that of `R` in `K`, to `K`. -/
private def henselianResidueLift {R H K : Type u} [CommRing R] [IsLocalRing R]
    [CommRing H] [IsLocalRing H] [Field K]
    [Algebra R H] [Algebra (ResidueField R) K] [Algebra R K]
    (e : separableClosure (ResidueField R) K ≃+* ResidueField H)
    (hRK : ∀ r : R, algebraMap R K r = algebraMap (ResidueField R) K (residue R r))
    (he : ∀ r : R, e (algebraMap (ResidueField R)
        (separableClosure (ResidueField R) K) (residue R r)) =
      residue H (algebraMap R H r)) :
    H →ₐ[R] K where
  toRingHom := (separableClosure (ResidueField R) K).subtype.comp
    (e.symm.toRingHom.comp (residue H))
  commutes' r := by
    change ((e.symm (residue H (algebraMap R H r)) :
      separableClosure (ResidueField R) K) : K) = algebraMap R K r
    rw [← he r, e.symm_apply_apply]
    exact (hRK r).symm

/-- Every point of a scheme lies in an affine open. -/
private theorem exists_isAffineOpen_containing (X : Scheme.{u}) (z : X) :
    ∃ U : X.Opens, IsAffineOpen U ∧ z ∈ U := by
  obtain ⟨U, hU, hz, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := X) (x := z) (U := ⊤) (by trivial)
  exact ⟨U, hU, hz⟩

/-- `structureSheafStalkFromLocalRing` maps the germ of a section over an affine open `U` to its
germ on the étale neighbourhood `Spec Γ(S, U)`. -/
private theorem structureSheafStalkFromLocalRing_germ_augmentedNeighborhood
    (U : S.Opens) (hU : IsAffineOpen U)
    (hx : s.hom (closedPoint s.residueField) ∈ U)
    [Algebra Γ(S, U) s.residueField]
    (hj : Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) s.residueField)) ≫ hU.fromSpec =
      s.hom)
    (a : Γ(S, U)) :
    structureSheafStalkFromLocalRing B S hS s
        (S.presheaf.germ U (s.hom (closedPoint s.residueField)) hx a) =
      (colimit.ι ((Functor.Elements.π (geometricPointFiber B S hS s)).op ⋙
        (SmallEtale.structureSheaf B S hS).obj)
        (op (augmentedNeighborhood B S hS s Γ(S, U) hU.fromSpec hj
          (CostructuredArrow.mk (Y := ⟨CommAlgCat.of Γ(S, U) Γ(S, U), inferInstance⟩)
            (CommAlgCat.ofHom (Algebra.ofId Γ(S, U) s.residueField)))))).hom
        ((Scheme.ΓSpecIso (.of Γ(S, U))).inv a) := by
  classical
  let A := Γ(S, U)
  let x := s.hom (closedPoint s.residueField)
  let j : Spec (.of A) ⟶ S := hU.fromSpec
  let C₀ : CommAlgCat.AugmentedEtale A s.residueField :=
    CostructuredArrow.mk (Y := ⟨CommAlgCat.of A A, inferInstance⟩)
      (CommAlgCat.ofHom (Algebra.ofId A s.residueField))
  rw [structureSheafStalkFromLocalRing_open_germ]
  let W := zariskiNeighborhood B S hS s x rfl ⟨U, hx⟩
  let N := augmentedNeighborhood B S hS s A j hj C₀
  have hf : hU.isoSpec.inv ≫ B.inclusion.map W.1.obj.hom =
      B.inclusion.map N.1.obj.hom := by
    change hU.isoSpec.inv ≫ U.ι = Spec.map (CommRingCat.ofHom (algebraMap A A)) ≫ j
    rw [show CommRingCat.ofHom (algebraMap A A) = 𝟙 (CommRingCat.of A) from rfl,
      Spec.map_id, Category.id_comp]
    exact hU.isoSpec_inv_ι
  have hp : N.2.1 ≫ hU.isoSpec.inv = W.2.1 :=
    (cancel_mono U.ι).1 <| (Category.assoc _ _ _).trans
      ((congrArg (fun z ↦ N.2.1 ≫ z) hU.isoSpec_inv_ι).trans
        (hj.trans W.2.2.symm))
  have hw := colimit_ι_etaleNeighborhoodHom B S hS s N W hU.isoSpec.inv hf hp
    (U.topIso.inv a)
  have hv : hU.isoSpec.inv.appTop (U.topIso.inv a) =
      (Scheme.ΓSpecIso (.of A)).inv a := by
    rw [hU.isoSpec_inv_appTop]
    change (Scheme.ΓSpecIso (.of A)).inv (U.topIso.hom (U.topIso.inv a)) = _
    rw [Iso.inv_hom_id_apply]
  exact hw.symm.trans (congrArg
    ((colimit.ι ((Functor.Elements.π (geometricPointFiber B S hS s)).op ⋙
      (SmallEtale.structureSheaf B S hS).obj) (op N)).hom) hv)

/-- A geometric point factors through every affine open that contains its image. -/
private theorem Spec_map_germ_stalkClosedPointTo_fromSpec (S : Scheme.{u})
    (s : GeometricPoint S) {U : S.Opens} (hU : IsAffineOpen U)
    (hx : s.hom (closedPoint s.residueField) ∈ U) :
    Spec.map (S.presheaf.germ U _ hx ≫ Scheme.stalkClosedPointTo s.hom) ≫ hU.fromSpec =
      s.hom := by
  rw [Spec.map_comp, Category.assoc]
  change Spec.map (Scheme.stalkClosedPointTo s.hom) ≫ hU.fromSpecStalk hx = s.hom
  rw [hU.fromSpecStalk_eq_fromSpecStalk hx]
  exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk s.hom

/-- Let `U = Spec A` be an affine open neighbourhood of the image of `s`, `R` the local ring of `S`
there and `H` an `R`-algebra with a homomorphism `π` to the field `K` of `s`. If `H` is ind-étale
over `A` and every homomorphism `C ⟶ K` from an étale `A`-algebra lifts uniquely to `H`, then `H` is
the stalk of the étale structure sheaf. -/
private theorem exists_stalk_equiv_of_isAffineOpen {U : S.Opens} (hU : IsAffineOpen U)
    (hx : s.hom (closedPoint s.residueField) ∈ U) {H : Type u} [CommRing H]
    [Algebra (S.presheaf.stalk (s.hom (closedPoint s.residueField))) H]
    [Algebra Γ(S, U) H] [Algebra Γ(S, U) s.residueField]
    (hAH : algebraMap Γ(S, U) H = (algebraMap _ H).comp (S.presheaf.germ U _ hx).hom)
    (hAK : CommRingCat.ofHom (algebraMap Γ(S, U) s.residueField) =
      S.presheaf.germ U _ hx ≫ Scheme.stalkClosedPointTo s.hom)
    (π : H →ₐ[Γ(S, U)] s.residueField)
    (hind : (CommAlgCat.etale.{u} Γ(S, U)).ind.{u} (CommAlgCat.of Γ(S, U) H))
    (hlift : ∀ C : CommAlgCat.AugmentedEtale Γ(S, U) s.residueField,
      ∃! f : C.left.obj →ₐ[Γ(S, U)] H, π.comp f = C.hom.hom) :
    ∃ e : H ≃+* ↥(etaleStalk B S hS s (SmallEtale.structureSheaf B S hS).obj),
      (∀ r, e (algebraMap _ H r) = structureSheafStalkFromLocalRing B S hS s r) ∧
      ∀ a, structureSheafStalkToGeometricField B S hS s (e a) = π a := by
  let x := s.hom (closedPoint s.residueField)
  let : Algebra Γ(S, U) (S.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk S.presheaf ⟨x, hx⟩
  let p := (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  have : IsLocalization.AtPrime (S.presheaf.stalk x) p := hU.isLocalization_stalk ⟨x, hx⟩
  have hj : Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) s.residueField)) ≫ hU.fromSpec =
      s.hom := by
    rw [hAK]
    exact Spec_map_germ_stalkClosedPointTo_fromSpec S s hU hx
  obtain ⟨e, he, hπ⟩ :=
    exists_stalk_equiv_of_augmentedEtale B S hS s Γ(S, U) H hU.fromSpec hj π hind hlift
  have hbase : e.toRingHom.comp (algebraMap (S.presheaf.stalk x) H) =
      structureSheafStalkFromLocalRing B S hS s :=
    IsLocalization.ringHom_ext p.primeCompl <| RingHom.ext fun a ↦
      ((congrArg e (RingHom.congr_fun hAH a)).symm.trans (he _ a)).trans
        (structureSheafStalkFromLocalRing_germ_augmentedNeighborhood B S hS s U hU hx hj a).symm
  exact ⟨e, RingHom.congr_fun hbase, hπ⟩

/-- There is an isomorphism as in `strictHenselizationEquivEtaleStalk`. -/
theorem nonempty_strictHenselizationEquivEtaleStalk
    (T : IsLocalRing.HenselizationTower
        (S.presheaf.stalk (s.hom (closedPoint s.residueField)))
        (separableClosure (ResidueField
          (S.presheaf.stalk (s.hom (closedPoint s.residueField))))
          s.residueField)) :
    Nonempty { e : T.strictHenselization ≃+*
        ↥(etaleStalk B S hS s
          (SmallEtale.structureSheaf B S hS).obj) //
      (∀ r, e (algebraMap
        (S.presheaf.stalk (s.hom (closedPoint s.residueField)))
        T.strictHenselization r) = structureSheafStalkFromLocalRing B S hS s r) ∧
      (∀ a, structureSheafStalkToGeometricField B S hS s (e a) =
        ((T.strictHenselizationResidueEquiv.symm
          (residue T.strictHenselization a) :
            separableClosure (ResidueField
              (S.presheaf.stalk (s.hom (closedPoint s.residueField))))
              s.residueField) : s.residueField)) } := by
  let x := s.hom (closedPoint s.residueField)
  let U := (exists_isAffineOpen_containing S x).choose
  have hU : IsAffineOpen U := (exists_isAffineOpen_containing S x).choose_spec.1
  have hx : x ∈ U := (exists_isAffineOpen_containing S x).choose_spec.2
  let R := S.presheaf.stalk x
  let k := ResidueField R
  let K := s.residueField
  let H := T.strictHenselization
  let e : separableClosure k K ≃+* ResidueField H := T.strictHenselizationResidueEquiv
  let : Algebra R K := ((algebraMap k K).comp (residue R)).toAlgebra
  let A := Γ(S, U)
  let : Algebra A R := TopCat.Presheaf.algebra_section_stalk S.presheaf ⟨x, hx⟩
  let : Algebra A k := ((residue R).comp (algebraMap A R)).toAlgebra
  let : Algebra A H := ((algebraMap R H).comp (algebraMap A R)).toAlgebra
  let : Algebra A K := ((algebraMap R K).comp (algebraMap A R)).toAlgebra
  have : IsScalarTower A R H := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A R K := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A k K := .of_algebraMap_eq fun _ ↦ rfl
  let π : H →ₐ[A] K := (henselianResidueLift e (fun _ ↦ rfl)
    T.strictHenselizationResidueEquiv_residue).restrictScalars A
  let p := (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  have : IsLocalization.AtPrime R p := hU.isLocalization_stalk ⟨x, hx⟩
  have h := exists_stalk_equiv_of_isAffineOpen B S hS s hU hx (H := H) rfl
    (congrArg (S.presheaf.germ U x hx ≫ ·)
      (S.residue_descResidueField (Scheme.stalkClosedPointTo s.hom))) π
    (CommAlgCat.ind_etale_comp (CommAlgCat.ind_etale_atPrime A R p)
      (IsHenselization.ind_etale_of_universe_le (separableClosure k K)))
    (existsUnique_lift_augmentedEtale e π fun _ ↦ rfl)
  exact ⟨⟨h.choose, h.choose_spec⟩⟩

/-- The stalk of the étale structure sheaf at a geometric point is the strict henselization of the
local ring at its image, for the separable closure of the residue field in the field of the point.
The isomorphism respects the maps from the local ring and to the field. -/
@[stacks 04HX "the strict-henselization identification"]
noncomputable def strictHenselizationEquivEtaleStalk
    (T : IsLocalRing.HenselizationTower
        (S.presheaf.stalk (s.hom (closedPoint s.residueField)))
        (separableClosure (ResidueField
          (S.presheaf.stalk (s.hom (closedPoint s.residueField))))
          s.residueField)) :
    { e : T.strictHenselization ≃+*
        ↥(etaleStalk B S hS s
          (SmallEtale.structureSheaf B S hS).obj) //
      (∀ r, e (algebraMap
        (S.presheaf.stalk (s.hom (closedPoint s.residueField)))
        T.strictHenselization r) = structureSheafStalkFromLocalRing B S hS s r) ∧
      (∀ a, structureSheafStalkToGeometricField B S hS s (e a) =
        ((T.strictHenselizationResidueEquiv.symm
          (residue T.strictHenselization a) :
            separableClosure (ResidueField
              (S.presheaf.stalk (s.hom (closedPoint s.residueField))))
              s.residueField) : s.residueField)) } :=
  Classical.choice (nonempty_strictHenselizationEquivEtaleStalk B S hS s T)

end AlgebraicGeometry
