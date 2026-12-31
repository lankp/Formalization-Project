/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/Differentials/Stalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Preliminaries.CommutativeAlgebra.Kaehler.Colimit
public import Preliminaries.SheavesOfModules.Differentials
import Preliminaries.Tags.StacksAttribute

/-!
# Stalks of the sheaf of differentials

## Main definitions

* `AlgebraicGeometry.SheafOfModules.presheafStalkRingDirectLimitIso`: the stalk of a presheaf of
  commutative rings is the direct limit of its sections.
* `AlgebraicGeometry.SheafOfModules.presheafStalkAdditiveDirectLimitIso`: the stalk of a presheaf of
  abelian groups is the direct limit of its sections.
* `AlgebraicGeometry.SheafOfModules.omegaColimLinearEquiv`: the differentials of a directed colimit
  of algebras are the colimit of the differentials.
* `AlgebraicGeometry.SheafOfModules.kaehlerDifferentialRingEquiv`: the isomorphism of the
  differentials of isomorphic algebras.

## References

* [Stacks Project, Tag 031G](https://stacks.math.columbia.edu/tag/031G)
* [Stacks Project, Tag 08TD](https://stacks.math.columbia.edu/tag/08TD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits PresheafOfModules TopologicalSpace Opposite

universe u v

namespace AlgebraicGeometry.SheafOfModules

/-- The morphism from the presheaf of the differentials of the sections to its sheafification. -/
noncomputable def toSectionwiseDifferentialsSheaf {X : TopCat.{u}}
    {O₁ O₂ : TopCat.Sheaf CommRingCat.{max u v} X} (φ : O₁ ⟶ O₂) :
    PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' φ.hom ⟶
      (sectionwiseDifferentialsSheaf φ).val := by
  letI : HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{max u v} :=
    hasSheafifyEssentiallySmallSite.{_, _, _, _, max u v} _ _
  letI : (Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{max u v} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_, _, _, _, max u v} _
  exact (PresheafOfModules.sheafificationAdjunction (J := Opens.grothendieckTopology X)
    (𝟙 (underlyingRingSheaf O₂).obj)).unit.app
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' φ.hom)

add_to_stacks 08TD AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise

/-- The isomorphism of the sheaf of differentials with the sheafification sends `d f` to the image
of `d f`. -/
@[simp]
theorem moduleOfDifferentialsIsoSectionwise_hom_app_d {X : TopCat.{u}}
    {O₁ O₂ : TopCat.Sheaf CommRingCat.{max u v} X} (φ : O₁ ⟶ O₂)
    (U : (Opens X)ᵒᵖ) (f : O₂.obj.obj U) :
    ((moduleOfDifferentialsIsoSectionwise φ).hom.val.app U).hom
        ((universalDerivation φ).d f) =
      ((toSectionwiseDifferentialsSheaf φ).app U).hom
        ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' φ.hom).d f) :=
  PresheafOfModulesOfCommRing.Derivation.congr_d
    (moduleOfDifferentialsIsoSectionwise_compatible φ) f

/-! ### The stalk of a presheaf of commutative rings as a direct limit -/

/-- The transition maps of a diagram of commutative rings. -/
abbrev stalkDiagramMap {I : Type u} [Preorder I] (F : I ⥤ CommRingCat.{u}) (i j : I) (h : i ≤ j) :
    ToType (F.obj i) → ToType (F.obj j) :=
  fun x ↦ (F.map (homOfLE h)).hom x

/-- The direct limit of a diagram of commutative rings. -/
abbrev stalkDiagramDirectLimit {I : Type u} [Preorder I] (F : I ⥤ CommRingCat.{u}) :=
  Ring.DirectLimit (fun i ↦ ToType (F.obj i)) (fun i j h ↦ stalkDiagramMap F i j h)

/-- The direct limit of a diagram of commutative rings, as a cocone. -/
noncomputable def stalkDiagramDirectLimitCocone {I : Type u} [Preorder I]
    (F : I ⥤ CommRingCat.{u}) : Cocone F where
  pt := CommRingCat.of (stalkDiagramDirectLimit F)
  ι := NatTrans.mk
    (fun i ↦ CommRingCat.ofHom
      (Ring.DirectLimit.of (G := fun i ↦ ToType (F.obj i))
        (f := fun i j h ↦ stalkDiagramMap F i j h) i))
    (by
      intro i j g
      apply ConcreteCategory.hom_ext
      intro x
      rw [Subsingleton.elim g (homOfLE g.le)]
      exact Ring.DirectLimit.of_f (G := fun i ↦ ToType (F.obj i))
        (f := fun i j h ↦ stalkDiagramMap F i j h) g.le x)

/-- The components of a cocone are compatible with the transition maps. -/
theorem stalkDiagramDirectLimit_cocone_compat {I : Type u} [Preorder I]
    (F : I ⥤ CommRingCat.{u}) (s : Cocone F) (i j : I) (h : i ≤ j) (x : ToType (F.obj i)) :
    (s.ι.app j).hom (stalkDiagramMap F i j h x) = (s.ι.app i).hom x :=
  s.w_apply (homOfLE h) x

/-- The homomorphism out of the direct limit that a cocone gives. -/
noncomputable def stalkDiagramDirectLimitDesc {I : Type u} [Preorder I]
    (F : I ⥤ CommRingCat.{u}) (s : Cocone F) :
    stalkDiagramDirectLimit F →+* ToType s.pt :=
  Ring.DirectLimit.lift (fun i ↦ ToType (F.obj i))
    (fun i j h ↦ stalkDiagramMap F i j h) _ (fun i ↦ (s.ι.app i).hom)
    (stalkDiagramDirectLimit_cocone_compat F s)

/-- The homomorphism `stalkDiagramDirectLimitDesc` on the image of a member. -/
theorem stalkDiagramDirectLimitDesc_of {I : Type u} [Preorder I]
    (F : I ⥤ CommRingCat.{u}) (s : Cocone F) (i : I) (x : ToType (F.obj i)) :
    stalkDiagramDirectLimitDesc F s (Ring.DirectLimit.of _ _ i x) = (s.ι.app i).hom x :=
  Ring.DirectLimit.lift_of (P := ToType s.pt) (g := fun i ↦ (s.ι.app i).hom)
    (Hg := stalkDiagramDirectLimit_cocone_compat F s) i x

/-- The direct limit of a directed diagram of commutative rings is its colimit. -/
noncomputable def stalkDiagramDirectLimitIsColimit {I : Type u} [Preorder I]
    (F : I ⥤ CommRingCat.{u}) :
    IsColimit (stalkDiagramDirectLimitCocone F) where
  desc s := CommRingCat.ofHom (stalkDiagramDirectLimitDesc F s)
  fac s i := by
    ext x
    exact stalkDiagramDirectLimitDesc_of F s i x
  uniq s m hm := by
    apply CommRingCat.hom_ext
    change m.hom = stalkDiagramDirectLimitDesc F s
    apply Ring.DirectLimit.hom_ext
    intro i
    ext x
    exact (congrArg (fun n ↦ n.hom x) (hm i)).trans (stalkDiagramDirectLimitDesc_of F s i x).symm

/-- The isomorphism of the direct limit with the colimit, for commutative rings. -/
noncomputable def stalkDiagramDirectLimitIso {I : Type u} [Preorder I]
    (F : I ⥤ CommRingCat.{u}) :
    CommRingCat.of (stalkDiagramDirectLimit F) ≅ colimit F :=
  IsColimit.coconePointUniqueUpToIso (stalkDiagramDirectLimitIsColimit F) (colimit.isColimit F)

/-- The stalk of a presheaf of commutative rings is the direct limit of its sections. -/
noncomputable def presheafStalkRingDirectLimitIso {X : TopCat.{u}} (O : X.Presheaf CommRingCat.{u})
    (x : X) :
    CommRingCat.of
        (stalkDiagramDirectLimit ((CategoryTheory.orderDualEquivalence (OpenNhds x)).functor ⋙
          (OpenNhds.inclusion x).op ⋙ O)) ≅
      CommRingCat.of (O.stalk x) := by
  let e := CategoryTheory.orderDualEquivalence (OpenNhds x)
  let D := (OpenNhds.inclusion x).op ⋙ O
  let F := e.functor ⋙ D
  exact (stalkDiagramDirectLimitIso F) ≪≫ Functor.Final.colimitIso e.functor D

/-- The isomorphism with `colimit D` of a colimit over `e ⋙ D` for a final functor `e`, on the image
of a member. -/
private theorem coconePointUniqueUpToIso_colimitIso_apply {C : Type*} [Category C]
    {FC : C → C → Type*} {CC : C → Type*} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
    [ConcreteCategory C FC] {I J : Type*} [Category I] [Category J] (e : I ⥤ J)
    [e.Final] (D : J ⥤ C) [HasColimit D] [HasColimit (e ⋙ D)] {c : Cocone (e ⋙ D)}
    (hc : IsColimit c) (i : I) (z : ToType ((e ⋙ D).obj i)) (q : ToType c.pt)
    (hq : q = c.ι.app i z) :
    (hc.coconePointUniqueUpToIso (colimit.isColimit _) ≪≫ Functor.Final.colimitIso e D).hom q =
      colimit.ι D (e.obj i) z := by
  simp only [Iso.trans_hom, ConcreteCategory.comp_apply, hq]
  rw [← ConcreteCategory.comp_apply (c.ι.app i), IsColimit.comp_coconePointUniqueUpToIso_hom,
    ← ConcreteCategory.comp_apply]
  exact ConcreteCategory.congr_hom (Functor.Final.ι_colimitIso_hom e D i) z

/-- The isomorphism `presheafStalkRingDirectLimitIso` sends the image of a section to its germ. -/
theorem presheafStalkRingDirectLimitIso_apply_of {X : TopCat.{u}} (F : X.Presheaf CommRingCat.{u})
    (x : X) (i : OrderDual (OpenNhds x))
    (z : ToType (((CategoryTheory.orderDualEquivalence (OpenNhds x)).functor ⋙
      (OpenNhds.inclusion x).op ⋙ F).obj i)) :
    (presheafStalkRingDirectLimitIso F x).hom.hom (Ring.DirectLimit.of _ _ i z) =
      F.germ ((OpenNhds.inclusion x).obj
          ((CategoryTheory.orderDualEquivalence (OpenNhds x)).functor.obj i).unop) x
        ((CategoryTheory.orderDualEquivalence (OpenNhds x)).functor.obj i).unop.2 z := by
  classical
  let e := CategoryTheory.orderDualEquivalence (OpenNhds x)
  exact coconePointUniqueUpToIso_colimitIso_apply e.functor ((OpenNhds.inclusion x).op ⋙ F)
    (stalkDiagramDirectLimitIsColimit _) i z _ rfl

/-! ### The stalk of a presheaf of abelian groups as a direct limit -/

/-- The direct limit of a diagram of abelian groups. -/
abbrev additiveDiagramDirectLimit {I : Type u} [Preorder I] [DecidableEq I]
    (F : I ⥤ AddCommGrpCat.{u}) :=
  Module.DirectLimit (R := ℤ) (fun i ↦ ToType (F.obj i))
    (fun _ _ h ↦ ((F.map (homOfLE h)).hom).toIntLinearMap)

/-- The direct limit of a diagram of abelian groups, as a cocone. -/
noncomputable def additiveDiagramDirectLimitCocone {I : Type u} [Preorder I]
    [DecidableEq I] (F : I ⥤ AddCommGrpCat.{u}) : Cocone F where
  pt := AddCommGrpCat.of (additiveDiagramDirectLimit F)
  ι := NatTrans.mk
    (fun i ↦ AddCommGrpCat.ofHom
      (Module.DirectLimit.of ℤ I (fun i ↦ ToType (F.obj i))
        (fun _ _ h ↦ ((F.map (homOfLE h)).hom).toIntLinearMap) i).toAddMonoidHom)
    (by
      intro i j g
      ext x
      rw [Subsingleton.elim g (homOfLE g.le)]
      exact Module.DirectLimit.of_f)

/-- The components of a cocone of abelian groups are compatible with the transition maps. -/
theorem additiveDiagramDirectLimit_cocone_compat {I : Type u} [Preorder I]
    (F : I ⥤ AddCommGrpCat.{u}) (s : Cocone F) (i j : I) (hij : i ≤ j) (x : ToType (F.obj i)) :
    (s.ι.app j).hom.toIntLinearMap (((F.map (homOfLE hij)).hom).toIntLinearMap x) =
      (s.ι.app i).hom.toIntLinearMap x :=
  congrArg (fun f : F.obj i ⟶ s.pt ↦ f.hom x) (s.w (homOfLE hij))

/-- The homomorphism out of the direct limit of abelian groups that a cocone gives. -/
noncomputable def additiveDiagramDirectLimitDesc {I : Type u} [Preorder I]
    [DecidableEq I] (F : I ⥤ AddCommGrpCat.{u}) (s : Cocone F) :
    additiveDiagramDirectLimit F →+ ToType s.pt :=
  (Module.DirectLimit.lift ℤ I (fun i ↦ ToType (F.obj i))
    (fun _ _ h ↦ ((F.map (homOfLE h)).hom).toIntLinearMap)
    (fun i ↦ (s.ι.app i).hom.toIntLinearMap)
    (additiveDiagramDirectLimit_cocone_compat F s)).toAddMonoidHom

/-- The homomorphism `additiveDiagramDirectLimitDesc` as `Module.DirectLimit.lift`. -/
theorem additiveDiagramDirectLimitDesc_apply {I : Type u} [Preorder I]
    [DecidableEq I] (F : I ⥤ AddCommGrpCat.{u}) (s : Cocone F)
    (z : additiveDiagramDirectLimit F) :
    additiveDiagramDirectLimitDesc F s z =
      Module.DirectLimit.lift ℤ I (fun i ↦ ToType (F.obj i))
        (fun _ _ h ↦ ((F.map (homOfLE h)).hom).toIntLinearMap)
        (fun i ↦ (s.ι.app i).hom.toIntLinearMap)
        (additiveDiagramDirectLimit_cocone_compat F s) z :=
  rfl

/-- The homomorphism `additiveDiagramDirectLimitDesc` on the image of a member. -/
theorem additiveDiagramDirectLimitDesc_of {I : Type u} [Preorder I]
    [DecidableEq I] (F : I ⥤ AddCommGrpCat.{u}) (s : Cocone F) (i : I)
    (x : ToType (F.obj i)) :
    additiveDiagramDirectLimitDesc F s
        (Module.DirectLimit.of ℤ I (fun i ↦ ToType (F.obj i))
          (fun _ _ h ↦ ((F.map (homOfLE h)).hom).toIntLinearMap) i x) =
      (s.ι.app i).hom x :=
  (additiveDiagramDirectLimitDesc_apply ..).trans (Module.DirectLimit.lift_of ..)

/-- The direct limit of a directed diagram of abelian groups is its colimit. -/
noncomputable def additiveDiagramDirectLimitIsColimit {I : Type u} [Preorder I] [Nonempty I]
    [IsDirectedOrder I] [DecidableEq I] (F : I ⥤ AddCommGrpCat.{u}) :
    IsColimit (additiveDiagramDirectLimitCocone F) where
  desc s := AddCommGrpCat.ofHom (additiveDiagramDirectLimitDesc F s)
  fac s i := by
    ext x
    exact additiveDiagramDirectLimitDesc_of F s i x
  uniq s m hm := by
    apply AddCommGrpCat.hom_ext
    ext z
    induction z using Module.DirectLimit.induction_on with
    | ih i x =>
        exact (congrArg (fun f ↦ f.hom x) (hm i)).trans
          (additiveDiagramDirectLimitDesc_of F s i x).symm

/-- The isomorphism of the direct limit with the colimit, for abelian groups. -/
noncomputable def additiveDiagramDirectLimitIso {I : Type u} [Preorder I] [Nonempty I]
    [IsDirectedOrder I] [DecidableEq I] (F : I ⥤ AddCommGrpCat.{u}) :
    AddCommGrpCat.of (additiveDiagramDirectLimit F) ≅ colimit F :=
  IsColimit.coconePointUniqueUpToIso (additiveDiagramDirectLimitIsColimit F)
    (colimit.isColimit F)

/-- The stalk of a presheaf of abelian groups is the direct limit of its sections. -/
noncomputable def presheafStalkAdditiveDirectLimitIso {X : TopCat.{u}}
    (F : X.Presheaf AddCommGrpCat.{u}) (x : X) [DecidableEq (OrderDual (OpenNhds x))] :
    AddCommGrpCat.of
        (additiveDiagramDirectLimit ((CategoryTheory.orderDualEquivalence (OpenNhds x)).functor ⋙
          (OpenNhds.inclusion x).op ⋙ F)) ≅
      AddCommGrpCat.of (F.stalk x) := by
  let e := CategoryTheory.orderDualEquivalence (OpenNhds x)
  let D := (OpenNhds.inclusion x).op ⋙ F
  let G := e.functor ⋙ D
  exact (additiveDiagramDirectLimitIso G) ≪≫ Functor.Final.colimitIso e.functor D

/-- The isomorphism `presheafStalkAdditiveDirectLimitIso` sends the image of a section to its germ.
-/
theorem presheafStalkAdditiveDirectLimitIso_apply_of {X : TopCat.{u}}
    (F : X.Presheaf AddCommGrpCat.{u}) (x : X) [DecidableEq (OrderDual (OpenNhds x))]
    (i : OrderDual (OpenNhds x))
    (z : ToType (((CategoryTheory.orderDualEquivalence (OpenNhds x)).functor ⋙
      (OpenNhds.inclusion x).op ⋙ F).obj i)) :
    (presheafStalkAdditiveDirectLimitIso F x).hom.hom
        (Module.DirectLimit.of ℤ (OrderDual (OpenNhds x))
          (fun i ↦ ToType (((CategoryTheory.orderDualEquivalence (OpenNhds x)).functor ⋙
            (OpenNhds.inclusion x).op ⋙ F).obj i))
          (fun _ _ h ↦ ((((CategoryTheory.orderDualEquivalence (OpenNhds x)).functor ⋙
            (OpenNhds.inclusion x).op ⋙ F).map (homOfLE h)).hom).toIntLinearMap) i z) =
      TopCat.Presheaf.germ F
        ((OpenNhds.inclusion x).obj
          ((CategoryTheory.orderDualEquivalence (OpenNhds x)).functor.obj i).unop) x
        ((CategoryTheory.orderDualEquivalence (OpenNhds x)).functor.obj i).unop.2 z := by
  classical
  let e := CategoryTheory.orderDualEquivalence (OpenNhds x)
  exact coconePointUniqueUpToIso_colimitIso_apply e.functor ((OpenNhds.inclusion x).op ⋙ F)
    (additiveDiagramDirectLimitIsColimit _) i z _ rfl

/-! ### The module of differentials of a colimit algebra -/

/-- The homomorphisms from the differentials of the members to those of the colimit are compatible.
-/
theorem omegaToColim_omegaTrans {I : Type u} [Preorder I]
    {R S : I → Type u} [∀ i, CommRing (R i)] [∀ i, CommRing (S i)]
    [∀ i, Algebra (R i) (S i)] (fR : ∀ ⦃i j⦄, i ≤ j → R i →+* R j)
    (fS : ∀ ⦃i j⦄, i ≤ j → S i →+* S j) (hsq : DCAG.KaehlerDifferential.Colimit.IsCompatible fR
      fS)
    (l k : I) (hlk : l ≤ k) (z : Ω[S l⁄R l]) :
    DCAG.KaehlerDifferential.Colimit.omegaToColim fR fS hsq k
      (DCAG.KaehlerDifferential.Colimit.omegaTrans fR fS hsq l k hlk z) =
      DCAG.KaehlerDifferential.Colimit.omegaToColim fR fS hsq l z := by
  have hz : z ∈ Submodule.span (S l) (Set.range (KaehlerDifferential.D (R l) (S l))) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hz using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      simp only [DCAG.KaehlerDifferential.Colimit.omegaTrans,
        DCAG.KaehlerDifferential.Colimit.omegaToColim, DCAG.KaehlerDifferential.Colimit.sqMap_D]
      congr 1
      exact Ring.DirectLimit.of_f hlk _
  | zero => simp
  | add p q _ _ hp hq => rw [map_add, map_add, map_add, hp, hq]
  | smul d p _ hp =>
      simp only [DCAG.KaehlerDifferential.Colimit.omegaTrans,
        DCAG.KaehlerDifferential.Colimit.omegaToColim,
        DCAG.KaehlerDifferential.Colimit.sqMap_smul] at hp ⊢
      rw [hp]
      congr 1
      exact Ring.DirectLimit.of_f hlk _

/-- The homomorphism `colimitComparison` as `Module.DirectLimit.lift`. -/
theorem omegaColimTheta_apply {I : Type u} [Preorder I]
    [DecidableEq I] {R S : I → Type u} [∀ i, CommRing (R i)] [∀ i, CommRing (S i)]
    [∀ i, Algebra (R i) (S i)] (fR : ∀ ⦃i j⦄, i ≤ j → R i →+* R j)
    (fS : ∀ ⦃i j⦄, i ≤ j → S i →+* S j) (hsq : DCAG.KaehlerDifferential.Colimit.IsCompatible fR
      fS)
    (z : DCAG.KaehlerDifferential.Colimit.OmegaColim fR fS hsq) :
    DCAG.KaehlerDifferential.Colimit.colimitComparison fR fS hsq z =
      Module.DirectLimit.lift ℤ I (fun i ↦ Ω[S i⁄R i])
        (DCAG.KaehlerDifferential.Colimit.omegaTrans fR fS hsq)
        (DCAG.KaehlerDifferential.Colimit.omegaToColim fR fS hsq)
        (fun l k hlk z ↦ omegaToColim_omegaTrans fR fS hsq l k hlk z) z :=
  rfl

/-- The homomorphism `colimitComparison` on the image of the differentials of a member. -/
theorem omegaColimTheta_ofΩ {I : Type u} [Preorder I]
    [DecidableEq I] {R S : I → Type u} [∀ i, CommRing (R i)] [∀ i, CommRing (S i)]
    [∀ i, Algebra (R i) (S i)] (fR : ∀ ⦃i j⦄, i ≤ j → R i →+* R j)
    (fS : ∀ ⦃i j⦄, i ≤ j → S i →+* S j) (hsq : DCAG.KaehlerDifferential.Colimit.IsCompatible fR
      fS) (i : I)
    (y : Ω[S i⁄R i]) :
    DCAG.KaehlerDifferential.Colimit.colimitComparison fR fS hsq
      (DCAG.KaehlerDifferential.Colimit.ofΩ fR fS
      hsq i y) =
      DCAG.KaehlerDifferential.Colimit.omegaToColim fR fS hsq i y := by
  rw [show DCAG.KaehlerDifferential.Colimit.ofΩ fR fS hsq i y =
      Module.DirectLimit.of ℤ I (fun i ↦ Ω[S i⁄R i]) (DCAG.KaehlerDifferential.Colimit.omegaTrans
        fR fS hsq) i y
      from rfl, omegaColimTheta_apply, Module.DirectLimit.lift_of]

/-- The map `colimitComparison` commutes with the multiplication by an element of the colimit. -/
theorem omegaColimTheta_of_smul {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    [DecidableEq I] {R S : I → Type u} [∀ i, CommRing (R i)] [∀ i, CommRing (S i)]
    [∀ i, Algebra (R i) (S i)] (fR : ∀ ⦃i j⦄, i ≤ j → R i →+* R j)
    (fS : ∀ ⦃i j⦄, i ≤ j → S i →+* S j) (hsq : DCAG.KaehlerDifferential.Colimit.IsCompatible fR
      fS)
    (hdirS : DirectedSystem S (fun _ _ h ↦ (fS h : S _ → S _)))
    (i : I) (c : S i) (ξ : DCAG.KaehlerDifferential.Colimit.OmegaColim fR fS hsq) :
    letI := DCAG.KaehlerDifferential.Colimit.alginf fR fS hsq
    letI : Module (DCAG.KaehlerDifferential.Colimit.Sinf fS)
      (DCAG.KaehlerDifferential.Colimit.OmegaColim fR fS hsq) :=
      DCAG.KaehlerDifferential.Colimit.omegaColimModule fR fS hsq hdirS
    DCAG.KaehlerDifferential.Colimit.colimitComparison fR fS hsq
        (Ring.DirectLimit.of S (fun _ _ h ↦ (fS h : S _ → S _)) i c • ξ) =
      Ring.DirectLimit.of S (fun _ _ h ↦ (fS h : S _ → S _)) i c •
        DCAG.KaehlerDifferential.Colimit.colimitComparison fR fS hsq ξ := by
  classical
  let := DCAG.KaehlerDifferential.Colimit.alginf fR fS hsq
  let : Module (DCAG.KaehlerDifferential.Colimit.Sinf fS)
    (DCAG.KaehlerDifferential.Colimit.OmegaColim fR fS hsq) :=
    DCAG.KaehlerDifferential.Colimit.omegaColimModule fR fS hsq hdirS
  refine ξ.induction_on fun j x ↦ ?_
  change DCAG.KaehlerDifferential.Colimit.colimitComparison fR fS hsq
    (DCAG.KaehlerDifferential.Colimit.actFun fR fS hsq hdirS _
      (DCAG.KaehlerDifferential.Colimit.ofΩ fR fS hsq j x)) = _
  rw [DCAG.KaehlerDifferential.Colimit.actFun_of]
  obtain ⟨m, him, hjm⟩ := IsDirected.directed (r := (· ≤ ·)) i j
  rw [DCAG.KaehlerDifferential.Colimit.actLevel_ofΩ_eq fR fS hsq hdirS i c j x him hjm,
    omegaColimTheta_ofΩ fR fS hsq]
  refine (DCAG.KaehlerDifferential.Colimit.sqMap_smul (R m) (S m)
    (DCAG.KaehlerDifferential.Colimit.Rinf fR) (DCAG.KaehlerDifferential.Colimit.Sinf fS) _ _ _
    (fS him c) _).trans ?_
  refine congrArg₂ (· • ·) (Ring.DirectLimit.of_f him c) ?_
  exact (omegaToColim_omegaTrans fR fS hsq j m hjm x).trans
    (omegaColimTheta_ofΩ fR fS hsq j x).symm

/-- The homomorphism from the colimit of the differentials to the differentials of the colimit. -/
noncomputable def omegaColimLinearMap {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    [DecidableEq I] {R S : I → Type u} [∀ i, CommRing (R i)] [∀ i, CommRing (S i)]
    [∀ i, Algebra (R i) (S i)] (fR : ∀ ⦃i j⦄, i ≤ j → R i →+* R j)
    (fS : ∀ ⦃i j⦄, i ≤ j → S i →+* S j) (hsq : DCAG.KaehlerDifferential.Colimit.IsCompatible fR
      fS)
    (hdirS : DirectedSystem S (fun _ _ h ↦ (fS h : S _ → S _))) :
    letI := DCAG.KaehlerDifferential.Colimit.alginf fR fS hsq
    letI : Module (DCAG.KaehlerDifferential.Colimit.Sinf fS)
      (DCAG.KaehlerDifferential.Colimit.OmegaColim fR fS hsq) :=
      DCAG.KaehlerDifferential.Colimit.omegaColimModule fR fS hsq hdirS
    DCAG.KaehlerDifferential.Colimit.OmegaColim fR fS hsq
      →ₗ[DCAG.KaehlerDifferential.Colimit.Sinf fS]
      @KaehlerDifferential (DCAG.KaehlerDifferential.Colimit.Rinf fR)
        (DCAG.KaehlerDifferential.Colimit.Sinf fS) _ _
        (DCAG.KaehlerDifferential.Colimit.alginf fR fS hsq) := by
  letI := DCAG.KaehlerDifferential.Colimit.alginf fR fS hsq
  letI : Module (DCAG.KaehlerDifferential.Colimit.Sinf fS)
    (DCAG.KaehlerDifferential.Colimit.OmegaColim fR fS hsq) :=
    DCAG.KaehlerDifferential.Colimit.omegaColimModule fR fS hsq hdirS
  let T := DCAG.KaehlerDifferential.Colimit.colimitComparison fR fS hsq
  exact
    { toFun := T
      map_add' := T.map_add
      map_smul' s ξ := s.induction_on fun i c ↦ omegaColimTheta_of_smul fR fS hsq hdirS i c ξ }

/-- The differentials of a directed colimit of algebras are the colimit of the differentials. -/
noncomputable def omegaColimLinearEquiv {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    [DecidableEq I] {R S : I → Type u} [∀ i, CommRing (R i)] [∀ i, CommRing (S i)]
    [∀ i, Algebra (R i) (S i)] (fR : ∀ ⦃i j⦄, i ≤ j → R i →+* R j)
    (fS : ∀ ⦃i j⦄, i ≤ j → S i →+* S j) (hsq : DCAG.KaehlerDifferential.Colimit.IsCompatible fR
      fS)
    (hdirS : DirectedSystem S (fun _ _ h ↦ (fS h : S _ → S _))) :
    letI := DCAG.KaehlerDifferential.Colimit.alginf fR fS hsq
    letI : Module (DCAG.KaehlerDifferential.Colimit.Sinf fS)
      (DCAG.KaehlerDifferential.Colimit.OmegaColim fR fS hsq) :=
      DCAG.KaehlerDifferential.Colimit.omegaColimModule fR fS hsq hdirS
    DCAG.KaehlerDifferential.Colimit.OmegaColim fR fS hsq
      ≃ₗ[DCAG.KaehlerDifferential.Colimit.Sinf fS]
      @KaehlerDifferential (DCAG.KaehlerDifferential.Colimit.Rinf fR)
        (DCAG.KaehlerDifferential.Colimit.Sinf fS) _ _
        (DCAG.KaehlerDifferential.Colimit.alginf fR fS hsq) := by
  letI := DCAG.KaehlerDifferential.Colimit.alginf fR fS hsq
  letI : Module (DCAG.KaehlerDifferential.Colimit.Sinf fS)
    (DCAG.KaehlerDifferential.Colimit.OmegaColim fR fS hsq) :=
    DCAG.KaehlerDifferential.Colimit.omegaColimModule fR fS hsq hdirS
  exact LinearEquiv.ofBijective (omegaColimLinearMap fR fS hsq hdirS)
    (DCAG.KaehlerDifferential.Colimit.colimitComparison_bijective fR fS hsq hdirS)

/-! ### Transport of Kähler differentials along ring equivalences -/

/-- Inverse homomorphisms of algebras give inverse homomorphisms of differentials. -/
theorem kaehlerDifferential_map_map_of_comp_eq_id {R R' A A' : Type u} [CommRing R] [CommRing R']
    [CommRing A] [CommRing A'] [Algebra R A] [Algebra R' A'] [Algebra R R'] [Algebra A A']
    [Algebra R A'] [IsScalarTower R A A'] [IsScalarTower R R' A'] [SMulCommClass R' A A']
    [Algebra R' R] [Algebra A' A] [Algebra R' A] [IsScalarTower R' A' A] [IsScalarTower R' R A]
    [SMulCommClass R A' A] (hA : ∀ a : A, algebraMap A' A (algebraMap A A' a) = a)
    (z : Ω[A⁄R]) :
    KaehlerDifferential.map R' R A' A (KaehlerDifferential.map R R' A A' z) = z := by
  have hz : z ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hz using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D, hA]
  | zero => simp
  | add z w _ _ hz hw => simp [hz, hw]
  | smul c z _ hz =>
      rw [LinearMap.map_smul, ← algebraMap_smul A' c (KaehlerDifferential.map R R' A A' z),
        LinearMap.map_smul, hz, ← algebraMap_smul A (algebraMap A A' c) z, hA]

/-- The isomorphism of the differentials of isomorphic algebras. -/
noncomputable def kaehlerDifferentialRingEquiv {R R' A A' : Type u} [CommRing R] [CommRing R']
    [CommRing A] [CommRing A'] [Algebra R A] [Algebra R' A'] (eR : R ≃+* R') (eA : A ≃+* A')
    (h : ∀ r, eA (algebraMap R A r) = algebraMap R' A' (eR r)) :
    letI : Algebra A A' := eA.toRingHom.toAlgebra
    letI : Module A (Ω[A'⁄R']) := Module.compHom _ eA.toRingHom
    Ω[A⁄R] ≃ₗ[A] Ω[A'⁄R'] := by
  letI : Algebra A A' := eA.toRingHom.toAlgebra
  letI : Algebra R R' := eR.toRingHom.toAlgebra
  letI : Algebra R A' := (eA.toRingHom.comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A A' := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : IsScalarTower R R' A' := IsScalarTower.of_algebraMap_eq h
  have : SMulCommClass R' A A' :=
    ⟨fun r a z ↦ by simp only [Algebra.smul_def]; ring⟩
  letI : Module A (Ω[A'⁄R']) := Module.compHom _ eA.toRingHom
  let f : Ω[A⁄R] →ₗ[A] Ω[A'⁄R'] := KaehlerDifferential.map R R' A A'
  letI : Algebra A' A := eA.symm.toRingHom.toAlgebra
  letI : Algebra R' R := eR.symm.toRingHom.toAlgebra
  letI : Algebra R' A := ((algebraMap R A).comp eR.symm.toRingHom).toAlgebra
  have : IsScalarTower R' A' A := by
    refine IsScalarTower.of_algebraMap_eq fun r ↦ eA.injective ?_
    change eA ((algebraMap R A) (eR.symm r)) = eA (eA.symm ((algebraMap R' A') r))
    rw [RingEquiv.apply_symm_apply, h, RingEquiv.apply_symm_apply]
  have : IsScalarTower R' R A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : SMulCommClass R A' A :=
    ⟨fun r a z ↦ by simp only [Algebra.smul_def]; ring⟩
  letI : Module A' (Ω[A⁄R]) := Module.compHom _ eA.symm.toRingHom
  let g : Ω[A'⁄R'] →ₗ[A'] Ω[A⁄R] := KaehlerDifferential.map R' R A' A
  exact { f with
    invFun := g
    left_inv := kaehlerDifferential_map_map_of_comp_eq_id fun a ↦ eA.symm_apply_apply a
    right_inv := kaehlerDifferential_map_map_of_comp_eq_id fun a ↦ eA.apply_symm_apply a }

/-- The isomorphism `kaehlerDifferentialRingEquiv` sends `d a` to `d` of the image of `a`. -/
theorem kaehlerDifferentialRingEquiv_D {R R' A A' : Type u} [CommRing R] [CommRing R']
    [CommRing A] [CommRing A'] [Algebra R A] [Algebra R' A'] (eR : R ≃+* R') (eA : A ≃+* A')
    (h : ∀ r, eA (algebraMap R A r) = algebraMap R' A' (eR r)) (a : A) :
    kaehlerDifferentialRingEquiv eR eA h (KaehlerDifferential.D R A a) =
      KaehlerDifferential.D R' A' (eA a) := by
  let : Algebra A A' := eA.toRingHom.toAlgebra
  let : Algebra R R' := eR.toRingHom.toAlgebra
  let : Algebra R A' := (eA.toRingHom.comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A A' := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : IsScalarTower R R' A' := IsScalarTower.of_algebraMap_eq h
  simp only [kaehlerDifferentialRingEquiv]
  exact KaehlerDifferential.map_D R R' A A' a

/-! ### Stalks of morphisms of presheaves of modules -/

/-- The homomorphism of stalks of a morphism of presheaves of modules, linear over the stalk of the
commutative rings. -/
noncomputable def presheafModuleStalkLinearMapCommRing {X : TopCat.{u}}
    {R : X.Presheaf CommRingCat.{u}}
    (M N : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)) (f : M ⟶ N) (x : X) :
    TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.presheaf x →ₗ[R.stalk x]
      TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) N.presheaf x where
  toFun := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
    ((PresheafOfModules.toPresheaf (R ⋙ forget₂ CommRingCat RingCat)).map f)
  map_add' _ _ := map_add _ _ _
  map_smul' r m := by
    obtain ⟨V, hV, s₀, rfl⟩ := TopCat.Presheaf.exists_germ_eq R r
    obtain ⟨W, hW, t₀, rfl⟩ := TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u}) M.presheaf m
    let U : Opens X := V ⊓ W
    have hx : x ∈ U := ⟨hV, hW⟩
    let s : R.obj (op U) := R.map (homOfLE inf_le_left).op s₀
    let t : M.obj (op U) := M.presheaf.map (homOfLE inf_le_right).op t₀
    have hnat : ∀ s : M.obj (op U),
        ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map
            ((PresheafOfModules.toPresheaf (R ⋙ forget₂ CommRingCat RingCat)).map f))
          (TopCat.Presheaf.germ (C := Ab.{u}) M.presheaf U x hx s) =
        TopCat.Presheaf.germ (C := Ab.{u}) N.presheaf U x hx ((f.app (op U)).hom s) :=
      fun s ↦ TopCat.Presheaf.stalkFunctor_map_germ_apply' U x hx
        ((PresheafOfModules.toPresheaf (R ⋙ forget₂ CommRingCat RingCat)).map f) s
    rw [← TopCat.Presheaf.germ_res_apply R (homOfLE inf_le_left) x hx s₀,
      ← TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u}) M.presheaf
        (homOfLE inf_le_right) x hx t₀]
    refine (congrArg _ (PresheafOfModules.germ_smul M x U hx s t).symm).trans
      ((hnat (s • t)).trans ?_)
    rw [(f.app (op U)).hom.map_smul s t]
    exact (PresheafOfModules.germ_smul N x U hx s _).trans (congrArg _ (hnat t).symm)




/-- The homomorphism on stalks sends the germ of a section to that of its image. -/
theorem presheafModuleStalkLinearMapCommRing_germ {X : TopCat.{u}}
    {R : X.Presheaf CommRingCat.{u}}
    (M N : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)) (f : M ⟶ N) (x : X)
    (U : Opens X) (hx : x ∈ U) (m : M.obj (op U)) :
    presheafModuleStalkLinearMapCommRing M N f x
        (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) M.presheaf U x hx m) =
      TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) N.presheaf U x hx ((f.app (op U)).hom m) := by
  change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
    ((PresheafOfModules.toPresheaf (R ⋙ forget₂ CommRingCat RingCat)).map f)
      (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) M.presheaf U x hx m) = _
  exact TopCat.Presheaf.stalkFunctor_map_germ_apply' U x hx
    ((PresheafOfModules.toPresheaf (R ⋙ forget₂ CommRingCat RingCat)).map f) m

/-! ### Transfer of linearity along a ring equivalence of the scalars -/

/-- A linear isomorphism is linear over an isomorphic ring. -/
noncomputable def linearEquivOfRingEquivScalars {R S : Type u} [CommRing R] [CommRing S]
    (eRS : R ≃+* S) {M N : Type u} [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    [Module S M] [Module S N] (hM : ∀ (r : R) (m : M), r • m = eRS r • m)
    (hN : ∀ (r : R) (n : N), r • n = eRS r • n) (f : M ≃ₗ[R] N) :
    M ≃ₗ[S] N where
  toFun := f
  map_add' := f.map_add
  map_smul' s m := by
    have h1 : s • m = (eRS.symm s : R) • m := by rw [hM, RingEquiv.apply_symm_apply]
    have h2 : (eRS.symm s : R) • f m = s • f m := by rw [hN, RingEquiv.apply_symm_apply]
    rw [RingHom.id_apply, h1, f.map_smul, h2]
  invFun := f.symm
  left_inv := f.left_inv
  right_inv := f.right_inv

/-- The isomorphism `linearEquivOfRingEquivScalars` is the given one as a map. -/
@[simp]
theorem linearEquivOfRingEquivScalars_apply {R S : Type u} [CommRing R] [CommRing S]
    (eRS : R ≃+* S) {M N : Type u} [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    [Module S M] [Module S N] (hM : ∀ (r : R) (m : M), r • m = eRS r • m)
    (hN : ∀ (r : R) (n : N), r • n = eRS r • n) (f : M ≃ₗ[R] N) (m : M) :
    linearEquivOfRingEquivScalars eRS hM hN f m = f m :=
  rfl

/-! ### The stalk of the sheaf of relative differentials -/

/-- The structure of module over `𝒪_{X, x}` on the stalk of the sheaf of differentials. -/
noncomputable instance moduleStalkModuleOfDifferentials {X : TopCat.{u}}
    {O₁ O₂ : TopCat.Sheaf CommRingCat.{u} X} (phi : O₁ ⟶ O₂) (x : X) :
    Module (ToType (O₂.presheaf.stalk x))
      (ToType (TopCat.Presheaf.stalk (moduleOfDifferentials.{u, u, u} phi).val.presheaf x)) :=
  inferInstanceAs (Module (ToType (O₂.presheaf.stalk x))
    (ToType (TopCat.Presheaf.stalk
      (show PresheafOfModules.{u} (O₂.presheaf ⋙ forget₂ CommRingCat RingCat) from
        (moduleOfDifferentials.{u, u, u} phi).val).presheaf x)))

end AlgebraicGeometry.SheafOfModules
