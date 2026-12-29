/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraPushforward/TransportedAddition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic

/-!
# Pushforward of a graded algebra: transported addition

The addition morphism `M ⨯ M ⟶ M` of a sheaf of modules, its transport along a functor
preserving the product `M ⨯ M`, and the comparison of the transported additions for the direct
image of sheaves of modules along a morphism of ringed topoi.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

open AlgebraicGeometry DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

namespace DCAG.Sheaves.GradedAlgebraPushforward

universe u u' v v' w w' x x'

/-- Two sheaves of sets on a site have a binary product. -/
instance hasBinaryProductSheafType {C : Type u} [Category.{v, u} C]
    {J : GrothendieckTopology C} (M N : Sheaf J (Type w)) : HasLimit (pair M N) :=
  inferInstance

/-- The addition morphism `M ⨯ M ⟶ M` of a sheaf of modules, the sum of the two projections. -/
noncomputable def modulePlusHom
    {C : Type u} [Category.{v, u} C] {J : GrothendieckTopology C}
    {O : Sheaf J RingCat.{w}} (M : SheafOfModules.{x} O) :
    M ⨯ M ⟶ M :=
  (Limits.prod.fst : M ⨯ M ⟶ M) + Limits.prod.snd

lemma underlyingAdditiveSheafPreservesFiniteLimits
    {C : Type u} [Category.{v, u} C] {J : GrothendieckTopology C} :
    PreservesFiniteLimits (sheafCompose J (forget AddCommGrpCat.{u})) := by
  have : PreservesFiniteLimits
      (sheafCompose J (forget AddCommGrpCat.{u}) ⋙ sheafToPresheaf J (Type u)) := by
    change PreservesFiniteLimits
      (sheafToPresheaf J AddCommGrpCat.{u} ⋙
        (Functor.whiskeringRight Cᵒᵖ AddCommGrpCat.{u} (Type u)).obj
          (forget AddCommGrpCat.{u}))
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf J _)

attribute [local instance] underlyingAdditiveSheafPreservesFiniteLimits

/-- The product comparison maps of two naturally isomorphic functors are intertwined by the
natural isomorphism. -/
lemma naturalIso_prodComparison_coherence
    {C : Type u} [Category.{v, u} C] {D : Type u'} [Category.{v', u'} D]
    (F G : C ⥤ D) (α : F ≅ G) (X Y : C)
    [HasBinaryProduct X Y]
    [HasBinaryProduct (F.obj X) (F.obj Y)]
    [HasBinaryProduct (G.obj X) (G.obj Y)] :
    prodComparison F X Y ≫ prod.map (α.hom.app X) (α.hom.app Y) =
      α.hom.app (X ⨯ Y) ≫ prodComparison G X Y := by
  apply Limits.prod.hom_ext
  · calc
      (prodComparison F X Y ≫ prod.map (α.hom.app X) (α.hom.app Y)) ≫ prod.fst =
          F.map prod.fst ≫ α.hom.app X := by simp
      _ = α.hom.app (X ⨯ Y) ≫ G.map prod.fst := α.hom.naturality _
      _ = (α.hom.app (X ⨯ Y) ≫ prodComparison G X Y) ≫ prod.fst := by simp
  · calc
      (prodComparison F X Y ≫ prod.map (α.hom.app X) (α.hom.app Y)) ≫ prod.snd =
          F.map prod.snd ≫ α.hom.app Y := by simp
      _ = α.hom.app (X ⨯ Y) ≫ G.map prod.snd := α.hom.naturality _
      _ = (α.hom.app (X ⨯ Y) ≫ prodComparison G X Y) ≫ prod.snd := by simp

/-- The addition of a sheaf of modules `M` transported along a functor `F` preserving the product
`M ⨯ M`: the morphism `F M ⨯ F M ⟶ F M` obtained from `F` applied to the addition of `M`. -/
noncomputable def transportedModuleAddition
    {C : Type u} [Category.{v, u} C] {D : Type u'} [Category.{v', u'} D]
    {J : GrothendieckTopology C} {O : Sheaf J RingCat.{w}}
    (F : SheafOfModules.{x} O ⥤ D) (M : SheafOfModules.{x} O)
    [HasBinaryProduct (F.obj M) (F.obj M)]
    [IsIso (prodComparison F M M)] : F.obj M ⨯ F.obj M ⟶ F.obj M :=
  inv (prodComparison F M M) ≫ F.map (modulePlusHom M)

/-- A natural isomorphism of functors intertwines the transported additions. -/
lemma naturalIso_transportedModuleAddition
    {C : Type u} [Category.{v, u} C] {D : Type u'} [Category.{v', u'} D]
    {J : GrothendieckTopology C} {O : Sheaf J RingCat.{w}}
    (F G : SheafOfModules.{x} O ⥤ D) (α : F ≅ G)
    (M : SheafOfModules.{x} O)
    [HasBinaryProduct (F.obj M) (F.obj M)] [IsIso (prodComparison F M M)]
    [HasBinaryProduct (G.obj M) (G.obj M)] [IsIso (prodComparison G M M)] :
    transportedModuleAddition F M ≫ α.hom.app M =
      prod.map (α.hom.app M) (α.hom.app M) ≫ transportedModuleAddition G M := by
  have hc := naturalIso_prodComparison_coherence F G α M M
  have hci : inv (prodComparison F M M) ≫ α.hom.app (M ⨯ M) =
      prod.map (α.hom.app M) (α.hom.app M) ≫ inv (prodComparison G M M) := by
    have hh := congrArg (fun q => inv (prodComparison F M M) ≫ q ≫
      inv (prodComparison G M M)) hc
    simpa [Category.assoc] using hh.symm
  change (inv (prodComparison F M M) ≫ F.map (modulePlusHom M)) ≫ α.hom.app M =
    prod.map (α.hom.app M) (α.hom.app M) ≫
      (inv (prodComparison G M M) ≫ G.map (modulePlusHom M))
  calc
    (inv (prodComparison F M M) ≫ F.map (modulePlusHom M)) ≫ α.hom.app M =
        (inv (prodComparison F M M) ≫ α.hom.app (M ⨯ M)) ≫ G.map (modulePlusHom M) := by
      calc
        (inv (prodComparison F M M) ≫ F.map (modulePlusHom M)) ≫ α.hom.app M =
            inv (prodComparison F M M) ≫
              (F.map (modulePlusHom M) ≫ α.hom.app M) := by simp [Category.assoc]
        _ = inv (prodComparison F M M) ≫
              (α.hom.app (M ⨯ M) ≫ G.map (modulePlusHom M)) := by
          rw [α.hom.naturality]
        _ = (inv (prodComparison F M M) ≫ α.hom.app (M ⨯ M)) ≫
              G.map (modulePlusHom M) := by simp [Category.assoc]
    _ = prod.map (α.hom.app M) (α.hom.app M) ≫
          (inv (prodComparison G M M) ≫ G.map (modulePlusHom M)) := by
      rw [hci]
      exact Category.assoc _ _ _

/-- An additive functor between sheaves of modules carries the addition of `M` to the addition of
its image, up to the product comparison. -/
lemma map_modulePlusHom
    {C : Type u} [Category.{v, u} C] {D : Type u'} [Category.{v', u'} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {O : Sheaf J RingCat.{w}} {O' : Sheaf K RingCat.{w'}}
    (F : SheafOfModules.{x} O ⥤ SheafOfModules.{x'} O') [F.Additive]
    (M : SheafOfModules.{x} O) :
    prodComparison F M M ≫ modulePlusHom (F.obj M) = F.map (modulePlusHom M) := by
  simp [modulePlusHom, Functor.map_add]

/-- The comparison between the underlying sheaf of a direct image of modules and the direct image
of the underlying sheaf intertwines the two additions. -/
lemma pushforwardModulesUnderlyingIso_addition
    {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
    [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
    [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
    [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
    [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
    (f : RingedToposHom X Y)
    (M : SheafOfModules ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O))
    [IsIso (prodComparison
      (f.pushforwardModules ⋙
        Sheaf.moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)) M M)]
    [IsIso (prodComparison
      (Sheaf.moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) ⋙
        f.toToposHom.pushforward) M M)] :
    transportedModuleAddition
        (f.pushforwardModules ⋙
          Sheaf.moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)) M ≫
      f.pushforwardModulesUnderlyingIso.hom.app M =
    prod.map
        (f.pushforwardModulesUnderlyingIso.hom.app M)
        (f.pushforwardModulesUnderlyingIso.hom.app M) ≫
      transportedModuleAddition
        (Sheaf.moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) ⋙
          f.toToposHom.pushforward) M :=
  naturalIso_transportedModuleAddition _ _ f.pushforwardModulesUnderlyingIso M

end DCAG.Sheaves.GradedAlgebraPushforward
