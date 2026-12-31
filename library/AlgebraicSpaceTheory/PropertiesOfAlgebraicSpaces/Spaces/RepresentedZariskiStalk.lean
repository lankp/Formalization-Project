/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedZariskiStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidRestriction.Restrict
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdentityNeighborhood
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedZariskiDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeBridge
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence

/-!
# Stalks of `ε^*` at the geometric points of a representable algebraic space

Let `X = yoneda.obj U` be the algebraic space represented by an object `U` of the big fppf site over
`S`, with underlying scheme `X_0`, and let `ε : (X_étale, 𝒪_X) ⟶ (X_{0,Zar}, 𝒪_{X_0})` be
`AlgebraicGeometry.Space.representedZariskiRingedToposHom`. For a
geometric point `x̄` of `X` lying over the point `x` of `X_0`, the stalk of `ε^*M` at `x̄` is
`M_x ⊗_{𝒪_{X_0, x}} 𝒪_{X, x̄}`.

## Main results

* `AlgebraicGeometry.toPresheafFiber_sheafFiberIsoOfAdjOfFiberIso_inv_sheafFiber_map`: the
  comparison of fibre functors along a continuous functor of sites, on germs.
-/

@[expose] public noncomputable section

attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry

universe z uC vC uD vD uA vA

variable {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C}
  {D : Type uD} [Category.{vD} D] {K : GrothendieckTopology D}
  (p : J.Point.{z}) (q : K.Point.{z}) (G : C ⥤ D) [G.IsContinuous J K]
  (e : G ⋙ q.fiber ≅ p.fiber)
  {A : Type uA} [Category.{vA} A] [HasProducts.{z} A] [HasColimitsOfSize.{z, z} A]
  {L : Sheaf J A ⥤ Sheaf K A} (adj : L ⊣ G.sheafPushforwardContinuous A J K)

/-- Let `G` be a continuous functor of sites with `q.fiber ∘ G ≅ p.fiber`. The direct image along
`G` of the skyscraper sheaf at `q` is the skyscraper sheaf at `p`. -/
def skyscraperSheafFunctorCompPushforwardIso :
    q.skyscraperSheafFunctor ⋙ G.sheafPushforwardContinuous A J K ≅ p.skyscraperSheafFunctor :=
  let ee := Functor.flipping.functor.mapIso
    (Functor.isoWhiskerRight (NatIso.op e.symm) (piConst (C := A)).flip)
  NatIso.ofComponents (fun N ↦ (fullyFaithfulSheafToPresheaf J A).preimageIso (ee.app N))
    (by intro N N' f; ext U; exact congrArg (fun k ↦ k.app U) (ee.hom.naturality f))

omit [HasColimitsOfSize.{z, z} A] in
/-- The component at `w` of `skyscraperSheafFunctorCompPushforwardIso` is the component at the lift
`e⁻¹ w`. -/
theorem skyscraperSheafFunctorCompPushforwardIso_hom_app_π (N : A) (U : C) (w : p.fiber.obj U) :
    ((skyscraperSheafFunctorCompPushforwardIso p q G e).hom.app N).hom.app (op U) ≫
        Pi.π (fun _ : p.fiber.obj U ↦ N) w =
      Pi.π (fun _ : q.fiber.obj (G.obj U) ↦ N) (e.inv.app U w) := by
  change Pi.map' (f := fun _ : q.fiber.obj (G.obj U) ↦ N) (g := fun _ : p.fiber.obj U ↦ N)
    (fun w ↦ e.inv.app U w) (fun _ ↦ 𝟙 N) ≫ Pi.π (fun _ : p.fiber.obj U ↦ N) w = _
  rw [Pi.map'_comp_π, Category.comp_id]

/-- The comparison of fibre functors along a continuous functor of sites, on germs. The germ at
`w ∈ p.fiber U` of a section of `F`, carried to the fibre at `q` of `L F` and then along
`φ : L F ⟶ M`, is the germ at the corresponding lift `e⁻¹ w ∈ q.fiber (G U)` of the transpose of `φ`
applied to that section. -/
theorem toPresheafFiber_sheafFiberIsoOfAdjOfFiberIso_inv_sheafFiber_map
    (F : Sheaf J A) (M : Sheaf K A) (φ : L.obj F ⟶ M) (U : C) (w : p.fiber.obj U) :
    p.toPresheafFiber U w F.obj ≫ (sheafFiberIsoOfAdjOfFiberIso p q G e adj).inv.app F ≫
        q.sheafFiber.map φ =
      (adj.homEquiv F M φ).hom.app (op U) ≫ q.toPresheafFiber (G.obj U) (e.inv.app U w) M.obj := by
  let M' := q.sheafFiber.obj M
  let adj₁ := adj.comp q.skyscraperSheafAdjunction
  let e' := skyscraperSheafFunctorCompPushforwardIso (A := A) p q G e
  let c := p.skyscraperSheafAdjunction.homEquiv F M'
    (((conjugateIsoEquiv adj₁ p.skyscraperSheafAdjunction).symm e').hom.app F ≫
      q.sheafFiber.map φ)
  have h1 := GrothendieckTopology.Point.toPresheafFiber_comp_skyscraperSheafAdjunction_homEquiv_symm
    p F M' c U w
  rw [Equiv.symm_apply_apply] at h1
  have h2 : c = adj₁.homEquiv F M' (q.sheafFiber.map φ) ≫ e'.hom.app M' :=
    Adjunction.mate_homEquiv adj₁ p.skyscraperSheafAdjunction e' (q.sheafFiber.map φ)
  have h3 : adj₁.homEquiv F M' (q.sheafFiber.map φ) =
      adj.homEquiv F M φ ≫ (G.sheafPushforwardContinuous A J K).map
        (q.skyscraperSheafAdjunction.homEquiv M M' (𝟙 _)) := by
    have h4 : q.skyscraperSheafAdjunction.homEquiv (L.obj F) M' (q.sheafFiber.map φ) =
        φ ≫ q.skyscraperSheafAdjunction.homEquiv M M' (𝟙 _) := by
      rw [← Adjunction.homEquiv_naturality_left, Category.comp_id]
    rw [Adjunction.comp_homEquiv, Equiv.trans_apply, h4, Adjunction.homEquiv_naturality_right]
  refine h1.trans ?_
  rw [h2, h3]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans
    (congrArg ((adj.homEquiv F M φ).hom.app (op U) ≫ ·)
      ((congrArg (_ ≫ ·) (skyscraperSheafFunctorCompPushforwardIso_hom_app_π p q G e M' U w)).trans
        (GrothendieckTopology.Point.skyscraperSheafAdjunction_unit_π q M (G.obj U)
          (e.inv.app U w))))

end AlgebraicGeometry

namespace AlgebraicGeometry.Space

open IsLocalRing

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {T : BigFppfOver B S hS}
  (x : GeometricPoint B S hS (yoneda.obj T))

/-- The point of the scheme underlying `T` under a geometric point of `yoneda.obj T`. -/
abbrev representedPoint : representedScheme B S hS T :=
  chartPoint B S hS (yoneda.obj T) (yonedaIdentityNeighborhood T x)

/-- A lift of `x̄` into the étale chart given by an open `V` composes with the inclusion of the
chart open to give `x̄`. -/
private theorem geometricFiber_comp_chartOpenOverι
    (V : (representedScheme B S hS T).Opens)
    (p : GeometricFiber B S hS (yoneda.obj T) x
      ((representedSchemeOpensToSmallEtale B S hS T).obj V)) :
    p.1 ≫ chartOpenOverι B S hS ((yonedaIdentityNeighborhood T x).chart) V =
      x.val.value := p.2

/-- A lift of `x̄` into the étale chart given by an open `V` of the scheme underlying `T` exists
only if the point under `x̄` lies in `V`. -/
theorem representedPoint_mem_of_geometricFiber
    (V : (representedScheme B S hS T).Opens)
    (p : GeometricFiber B S hS (yoneda.obj T) x
      ((representedSchemeOpensToSmallEtale B S hS T).obj V)) :
    representedPoint x ∈ V := by
  have h := geometricFiber_comp_chartOpenOverι x V p
  have hx : representedPoint x = V.ι.base
      (((BigFppfOver.toScheme B S hS).map p.1).base (closedPoint _)) := by
    have h' := congrArg (fun k : x.val.siteObject ⟶ T ↦ ((BigFppfOver.toScheme B S hS).map k).base
      (closedPoint (chartGeometricPoint (yonedaIdentityNeighborhood T x)).residueField)) h
    exact h'.symm.trans <| congrArg (fun k : (BigFppfOver.toScheme B S hS).obj x.val.siteObject ⟶
        representedScheme B S hS T ↦ k.base
          (closedPoint (chartGeometricPoint (yonedaIdentityNeighborhood T x)).residueField))
      ((BigFppfOver.toScheme B S hS).map_comp p.1
        (chartOpenOverι B S hS ((yonedaIdentityNeighborhood T x).chart) V))
  rw [hx]
  exact (((BigFppfOver.toScheme B S hS).map p.1).base (closedPoint _)).2

/-- Lifts of `x̄` into the étale chart given by an open of the scheme underlying `T` are unique. -/
theorem representedGeometricFiber_ext
    (V : (representedScheme B S hS T).Opens)
    (p q : GeometricFiber B S hS (yoneda.obj T) x
      ((representedSchemeOpensToSmallEtale B S hS T).obj V)) :
    p = q := by
  apply Subtype.ext
  apply Over.OverMorphism.ext
  apply ObjectProperty.hom_ext
  refine (cancel_mono V.ι).1 ?_
  have hp := geometricFiber_comp_chartOpenOverι x V p
  have hq := geometricFiber_comp_chartOpenOverι x V q
  exact congrArg (fun k ↦ k.left.hom) (hp.trans hq.symm)

/-- The inclusion of the Zariski opens of the scheme underlying `T` into the small étale site of
`yoneda.obj T` is continuous. -/
instance isContinuous_representedSchemeOpensToSmallEtale :
    (representedSchemeOpensToSmallEtale B S hS T).IsContinuous
      (Opens.grothendieckTopology ↥(representedScheme B S hS T))
      (SmallEtale.topology B S hS (yoneda.obj T)) :=
  have := _root_.AlgebraicGeometry.SmallEtale.isContinuous_opensToSmallEtale
    (associatedBigEtaleSite B) (representedScheme B S hS T)
        T.left.property
  Functor.isContinuous_comp _ _ _
    (_root_.AlgebraicGeometry.SmallEtale.topology (associatedBigEtaleSite B)
      (representedScheme B S hS T) T.left.property) _

/-- The point of the small étale site of `yoneda.obj T` given by `x̄`. -/
abbrev yonedaEtaleSitePoint :
    (SmallEtale.topology B S hS (yoneda.obj T)).Point.{u} :=
  etaleSitePoint B S hS (yoneda.obj T) x (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)

/-- The lifts of `x̄` into the étale chart given by an open `V` of the scheme underlying `T` are the
proofs that `V` contains the point under `x̄`. -/
def representedFiberIso :
    representedSchemeOpensToSmallEtale B S hS T ⋙
        (yonedaEtaleSitePoint x).fiber ≅
      (Opens.pointGrothendieckTopology (representedPoint x)).fiber :=
  NatIso.ofComponents (fun V ↦ Equiv.toIso
    { toFun := fun p ↦ ⟨⟨representedPoint_mem_of_geometricFiber x V p⟩⟩
      invFun := fun h ↦ ⟨chartOpenPoint B S hS (yonedaIdentityNeighborhood T x) V h.down.down,
        (chartOpenNeighborhood B S hS (yonedaIdentityNeighborhood T x) V h.down.down).point_comp⟩
      left_inv := fun p ↦ representedGeometricFiber_ext x V _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ })
    (fun _ ↦ by ext; exact Subsingleton.elim _ _)

/-- The matched pair of points of `ε`. The stalk at the point `x` of the scheme underlying `T` of a
sheaf of sets is the stalk at `x̄` of its inverse image along `ε`. -/
def representedSheafFiberIso :
    (Opens.pointGrothendieckTopology (representedPoint x)).sheafFiber (A := Type u) ≅
      (representedZariskiRingedToposHom
        B S hS T).toToposHom.inverseImage ⋙
        (yonedaEtaleSitePoint x).sheafFiber (A := Type u) :=
  (sheafFiberIsoOfAdjOfFiberIso (Opens.pointGrothendieckTopology (representedPoint x))
    (yonedaEtaleSitePoint x)
    (representedSchemeOpensToSmallEtale B S hS T)
    (representedFiberIso x)
    (representedZariskiRingedToposHom B S hS T).toToposHom.adj).symm

/-- The homomorphism `𝒪_{X_0, x} ⟶ 𝒪_{X, x̄}` of stalk rings along which `ε^*` extends scalars at
`x̄`, for the matched pair of points `AlgebraicGeometry.Space.representedSheafFiberIso`. -/
abbrev representedStalkRingMap :
    DCAG.ringFiber (Opens.pointGrothendieckTopology (representedPoint x))
        (representedScheme B S hS T).zariskiRingedTopos.O.obj →+*
      DCAG.ringFiber (yonedaEtaleSitePoint x)
        (smallEtaleRingedTopos B S hS (representedSpace T)).O.obj :=
  DCAG.Sheaves.StalkPullback.stalkRingMap
    (representedZariskiRingedToposHom
      B S hS T).toRingedToposModulesHom
    (yonedaEtaleSitePoint x) (Opens.pointGrothendieckTopology (representedPoint x))
    (representedSheafFiberIso x)

/-- On underlying sheaves of sets, the transpose of the inverse-image form of the structure map of
`ε` is its direct-image form. -/
theorem representedZariski_homEquiv_fSharpInverseImage :
    (representedZariskiRingedToposHom
      B S hS T).toToposHom.adj.homEquiv
        (Sheaf.ringSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf
          (representedScheme B S hS T).zariskiRingedTopos.O)))
        (Sheaf.ringSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedTopos B S hS (representedSpace T)).O)))
        ((sheafCompose (SmallEtale.topology B S hS (yoneda.obj T)) (forget RingCat.{u})).map
          (representedZariskiRingedToposHom
            B S hS T).toRingedToposModulesHom.fSharpInverseImage) =
      (sheafCompose (Opens.grothendieckTopology
        ↥(representedScheme B S hS T))
        (forget CommRingCat.{u})).map
            (representedZariskiRingedToposHom B S hS T).fSharp := by
  have h := DCAG.Sheaves.ToposPushforward.forget_map_commRingImageAdjunction_homEquiv
    (representedZariskiRingedToposHom B S hS T).toToposHom
    (representedScheme B S hS T).zariskiRingedTopos.O
    (smallEtaleRingedTopos B S hS (representedSpace T)).O
    (representedZariskiRingedToposHom B S hS T).fSharpInverseImage
  have h2 : (representedZariskiRingedToposHom
      B S hS T).fSharpInverseImage =
      ((DCAG.Sheaves.ToposPushforward.commRingImageAdjunction
        (representedZariskiRingedToposHom
          B S hS T).toToposHom).homEquiv _ _).symm
        (representedZariskiRingedToposHom B S hS T).fSharp := rfl
  rw [h2, Equiv.apply_symm_apply] at h
  exact h.symm

/-- On sections over an open `V`, the transpose of the inverse-image form of the structure map of
`ε` is the identification of `Γ(X_0, V)` with the functions on the scheme `V`. -/
theorem representedZariski_homEquiv_fSharpInverseImage_app
    (V : (representedScheme B S hS T).Opens)
    (s : (representedScheme
      B S hS T).zariskiRingedTopos.O.obj.obj (op V)) :
    ((representedZariskiRingedToposHom
      B S hS T).toToposHom.adj.homEquiv
        (Sheaf.ringSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf
          (representedScheme B S hS T).zariskiRingedTopos.O)))
        (Sheaf.ringSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedTopos B S hS (representedSpace T)).O)))
        ((sheafCompose (SmallEtale.topology B S hS (yoneda.obj T)) (forget RingCat.{u})).map
          (representedZariskiRingedToposHom
            B S hS T).toRingedToposModulesHom.fSharpInverseImage)).hom.app
        (op V) s = V.topIso.inv s := by
  rw [representedZariski_homEquiv_fSharpInverseImage (B := B) (S := S) (hS := hS) (T := T)]
  exact congrArg (fun k ↦ k.hom.app (op V) s) (RingedToposHom.comp_fSharp_forget
    (_root_.AlgebraicGeometry.SmallEtale.toZariskiAbstractRingedToposHom (associatedBigEtaleSite B)
      (representedScheme B S hS T) T.left.property)
    (representedSmallEtaleRingedToposHom B S hS T))

/-- On underlying sets, the germ at `x` of a regular function on an open `V` of the scheme
underlying `T`, carried to the fibre at `x̄` and along the structure map of `ε`, is the germ at `x̄`
of the same function on the étale chart `V ⟶ yoneda.obj T`. -/
theorem sheafFiber_map_representedSheafFiberIso_hom_app_toPresheafFiber
    (V : (representedScheme B S hS T).Opens)
    (hv : representedPoint x ∈ V)
    (s : (representedScheme
      B S hS T).zariskiRingedTopos.O.obj.obj (op V)) :
    ((yonedaEtaleSitePoint x).sheafFiber (A := Type u)).map
        ((sheafCompose (SmallEtale.topology B S hS (yoneda.obj T)) (forget RingCat.{u})).map
          (representedZariskiRingedToposHom
            B S hS T).toRingedToposModulesHom.fSharpInverseImage)
        ((representedSheafFiberIso x).hom.app
          (Sheaf.ringSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf
            (representedScheme B S hS T).zariskiRingedTopos.O)))
          ((Opens.pointGrothendieckTopology (representedPoint x)).toPresheafFiber V ⟨⟨hv⟩⟩
            (Sheaf.ringSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf
              (representedScheme
                B S hS T).zariskiRingedTopos.O))).obj s)) =
      (yonedaEtaleSitePoint x).toPresheafFiber
          ((representedSchemeOpensToSmallEtale B S hS T).obj V)
        ((representedFiberIso x).inv.app V ⟨⟨hv⟩⟩)
        (Sheaf.ringSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedTopos B S hS (representedSpace T)).O))).obj (V.topIso.inv s) := by
  refine (types_congr_hom (toPresheafFiber_sheafFiberIsoOfAdjOfFiberIso_inv_sheafFiber_map
    (Opens.pointGrothendieckTopology (representedPoint x)) (yonedaEtaleSitePoint x)
    (representedSchemeOpensToSmallEtale B S hS T)
    (representedFiberIso x)
    (representedZariskiRingedToposHom B S hS T).toToposHom.adj
    (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf
      (representedScheme B S hS T).zariskiRingedTopos.O))
    (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedTopos B S hS (representedSpace T)).O))
    ((sheafCompose (SmallEtale.topology B S hS (yoneda.obj T)) (forget RingCat.{u})).map
      (representedZariskiRingedToposHom
        B S hS T).toRingedToposModulesHom.fSharpInverseImage) V ⟨⟨hv⟩⟩) s).trans ?_
  exact congrArg (fun z ↦ (yonedaEtaleSitePoint x).toPresheafFiber
      ((representedSchemeOpensToSmallEtale B S hS T).obj V)
      ((representedFiberIso x).inv.app V ⟨⟨hv⟩⟩) (Sheaf.ringSheaf
        ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedTopos B S hS (representedSpace T)).O))).obj z)
    (representedZariski_homEquiv_fSharpInverseImage_app V s)

/-- The homomorphism of stalk rings of `ε`, on germs: the germ at `x` of a regular function on an
open `V` of the scheme underlying `T` goes to the germ at `x̄` of the same function on the étale
chart `V ⟶ yoneda.obj T`. -/
theorem representedStalkRingMap_toPresheafFiber
    (V : (representedScheme B S hS T).Opens)
    (hv : representedPoint x ∈ V)
    (s : (representedScheme
      B S hS T).zariskiRingedTopos.O.obj.obj (op V)) :
    representedStalkRingMap x ((Opens.pointGrothendieckTopology
      (representedPoint x)).toPresheafFiber
        V ⟨⟨hv⟩⟩
          (representedScheme B S hS T).zariskiRingedTopos.O.obj s) =
      (yonedaEtaleSitePoint x).toPresheafFiber
          ((representedSchemeOpensToSmallEtale B S hS T).obj V)
        ((representedFiberIso x).inv.app V ⟨⟨hv⟩⟩)
        (smallEtaleRingedTopos B S hS (representedSpace T)).O.obj (V.topIso.inv s) := by
  refine (DCAG.Sheaves.StalkPullback.stalkRingMap_toPresheafFiber
    (representedZariskiRingedToposHom
      B S hS T).toRingedToposModulesHom
    (yonedaEtaleSitePoint x) (Opens.pointGrothendieckTopology (representedPoint x))
    (representedSheafFiberIso x) V ⟨⟨hv⟩⟩ s).trans ?_
  refine (congrArg (fun z ↦ (DCAG.commRingPresheafFiberIso (yonedaEtaleSitePoint x)
      (smallEtaleRingedTopos B S hS (representedSpace T)).O.obj).hom.hom
    (DCAG.Sheaves.StalkTransport.ringStalkComparison (yonedaEtaleSitePoint x)
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedTopos B S hS
        (representedSpace T)).O)) z))
    (sheafFiber_map_representedSheafFiberIso_hom_app_toPresheafFiber x V hv s)).trans ?_
  refine (congrArg (DCAG.commRingPresheafFiberIso (yonedaEtaleSitePoint x)
      (smallEtaleRingedTopos B S hS (representedSpace T)).O.obj).hom.hom
    (DCAG.Sheaves.StalkTransport.ringStalkComparison_ringGerm (yonedaEtaleSitePoint x)
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedTopos B S hS
        (representedSpace T)).O))
      _ _ _)).trans ?_
  exact DCAG.commRingPresheafFiberIso_hom_toPresheafFiber (yonedaEtaleSitePoint x)
    (smallEtaleRingedTopos B S hS (representedSpace T)).O.obj
    ((representedSchemeOpensToSmallEtale B S hS T).obj V)
        ((representedFiberIso x).inv.app V ⟨⟨hv⟩⟩)
    (V.topIso.inv s)

/-- The homomorphism of stalk rings of `ε` is the canonical map of Stacks 05VP. Read through the
identification of the fibre at `x` of `𝒪_{X_0}` with the local ring `𝒪_{X_0, x}` and of the fibre at
`x̄` of `𝒪_X` with the étale local ring, it is the canonical map `𝒪_{X_0, x} ⟶ 𝒪_{X, x̄}` of the
identity chart. -/
theorem pointStalkRingEquiv_representedStalkRingMap
    (w : (representedScheme B S hS T).presheaf.stalk
      (representedPoint x)) :
    pointStalkRingEquiv B S hS (representedSpace T) x
        (representedStalkRingMap x ((Opens.pointFiberStalkIso (representedPoint x)
          (representedScheme B S hS T).presheaf).inv w)) =
      chartLocalRingToEtaleLocalRing B S hS (yoneda.obj T)
        (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)
            (yonedaIdentityNeighborhood T x) w := by
  obtain ⟨V₀, hv, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ w
  let V : (representedScheme B S hS T).Opens := V₀
  have h1 : (Opens.pointFiberStalkIso (representedPoint x)
    (representedScheme B S hS T).presheaf).inv
      ((representedScheme B S hS T).presheaf.germ V
        (representedPoint x) hv s) =
      (Opens.pointGrothendieckTopology (representedPoint x)).toPresheafFiber V ⟨⟨hv⟩⟩
        (representedScheme B S hS T).presheaf s :=
    ConcreteCategory.congr_hom (Opens.germ_pointFiberStalkInv (representedPoint x) _ V hv) s
  refine (congrArg (fun z ↦ pointStalkRingEquiv B S hS (representedSpace T) x
    (representedStalkRingMap x z)) h1).trans ?_
  refine (congrArg (pointStalkRingEquiv B S hS (representedSpace T) x)
    (representedStalkRingMap_toPresheafFiber x V hv s)).trans ?_
  refine (pointStalkRingEquiv_germ_neighborhood B S hS (representedSpace T) x
    (chartOpenNeighborhood B S hS (yonedaIdentityNeighborhood T x) V hv) (V.topIso.inv s)).trans ?_
  exact (chartLocalRingToEtaleLocalRing_germ_open B S hS
    (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)
      (yonedaIdentityNeighborhood T x) V hv s).symm

/-- The identification of the fibre of `𝒪_{X_0}` at the point of the site of opens attached to `x`
with the local ring `𝒪_{X_0, x}`. -/
abbrev representedZariskiFiberRingEquiv :
    DCAG.ringFiber (Opens.pointGrothendieckTopology (representedPoint x))
        (representedScheme B S hS T).zariskiRingedTopos.O.obj ≃+*
      (representedScheme B S hS T).presheaf.stalk
          (representedPoint x) :=
  (Opens.pointFiberStalkIso (representedPoint x)
    (representedScheme B S hS T).presheaf).commRingCatIsoToRingEquiv

/-- The fibre of an `𝒪_{X_0}`-module at the point of the site of opens attached to `x` is its
stalk at `x`, with scalars restricted along
`AlgebraicGeometry.Space.representedZariskiFiberRingEquiv`. -/
def representedZariskiFiberStalkIso :
    DCAG.sheafModuleFiberOfCommRing (Opens.pointGrothendieckTopology (representedPoint x))
        (representedScheme B S hS T).zariskiRingedTopos.O ≅
      DCAG.ModuleSkyscraper.modulesStalkFunctor
          (representedScheme B S hS T)
          (representedPoint x) ⋙
        ModuleCat.restrictScalars (representedZariskiFiberRingEquiv x).toRingHom :=
  Opens.moduleFiberStalkFunctorIsoOfCommRing (representedPoint x)
      (representedScheme B S hS T).sheaf ≪≫
    Functor.isoWhiskerLeft _ (ModuleCat.restrictScalarsComp'.{u}
      (representedZariskiFiberRingEquiv x).toRingHom
      (AlgebraicGeometry.ringCatStalkRingEquiv (representedPoint x)).symm.toRingHom
      (Opens.commRingFiberStalkHom (representedPoint x)
        (representedScheme B S hS T).sheaf).hom
      (RingHom.ext fun z ↦
        ((SemilinearStalk.commStalkIso _ _).ringCatIsoToRingEquiv.symm_apply_apply _).symm.trans
          (congrArg (SemilinearStalk.commStalkIso _ _).ringCatIsoToRingEquiv.symm
            (ConcreteCategory.congr_hom (Opens.commRingFiberStalkHom_comp_commStalkIso
              (representedPoint x)
              (representedScheme B S hS T).sheaf) z)))) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (AffineRelativeTorAmplitude.modulesStalkRestrictScalarsFunctorIso
      (representedScheme B S hS T) (representedPoint x)) _

/-- The homomorphism `𝒪_{X_0, x} ⟶ (𝒪_X)_{x̄}` along which the stalk of `ε^*` is a base change: the
canonical map of Stacks 05VP of the identity chart, on the fibre at `x̄`. -/
abbrev representedStalkBaseChangeMap :
    (representedScheme B S hS T).presheaf.stalk
        (representedPoint x) →+*
      DCAG.ringFiber (yonedaEtaleSitePoint x)
        (smallEtaleRingedTopos B S hS (representedSpace T)).O.obj :=
  (pointStalkRingEquiv B S hS (representedSpace T) x).symm.toRingHom.comp
    (chartLocalRingToEtaleLocalRing B S hS (yoneda.obj T)
      (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T) (yonedaIdentityNeighborhood T x))

/-- The homomorphism of stalk rings of `ε` is
`AlgebraicGeometry.Space.representedStalkBaseChangeMap` precomposed with the identification of the
fibre with the local ring. -/
theorem representedStalkBaseChangeMap_comp :
    (representedStalkBaseChangeMap x).comp (representedZariskiFiberRingEquiv x).toRingHom =
      representedStalkRingMap x := by
  refine RingHom.ext fun z ↦ ?_
  have h := pointStalkRingEquiv_representedStalkRingMap x
    ((representedZariskiFiberRingEquiv x) z)
  have hz : (Opens.pointFiberStalkIso (representedPoint x)
      (representedScheme B S hS T).presheaf).inv
          ((representedZariskiFiberRingEquiv x) z) = z :=
    (representedZariskiFiberRingEquiv x).symm_apply_apply z
  rw [hz] at h
  exact (pointStalkRingEquiv B S hS (representedSpace T) x).symm_apply_eq.2 h.symm

/-- The stalk of `ε^*` at `x̄` is a base change of the stalk at `x` (Stacks 05V5 for `ε`):
`(ε^*M)_{x̄} ≅ M_x ⊗_{𝒪_{X_0, x}} 𝒪_{X, x̄}`, naturally in the `𝒪_{X_0}`-module `M`. -/
def representedZariskiPullbackStalkIso :
    representedZariskiModulePullback B S hS T ⋙
        DCAG.sheafModuleFiberOfCommRing (yonedaEtaleSitePoint x)
          (smallEtaleRingedTopos B S hS (representedSpace T)).O ≅
      DCAG.ModuleSkyscraper.modulesStalkFunctor
          (representedScheme B S hS T)
          (representedPoint x) ⋙
        ModuleCat.extendScalars (representedStalkBaseChangeMap x) :=
  Functor.isoWhiskerRight (eqToIso
      (RingedToposHom.pullbackModules_eq_pullbackModules_toRingedToposModulesHom
        (representedZariskiRingedToposHom B S hS T))) _ ≪≫
    DCAG.Sheaves.StalkPullback.stalkFunctorIso
      (representedZariskiRingedToposHom
        B S hS T).toRingedToposModulesHom
      (yonedaEtaleSitePoint x) (Opens.pointGrothendieckTopology (representedPoint x))
      (representedSheafFiberIso x) ≪≫
    Functor.isoWhiskerRight (representedZariskiFiberStalkIso x) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      (eqToIso (congrArg (fun φ ↦ ModuleCat.restrictScalars
          (representedZariskiFiberRingEquiv x).toRingHom ⋙ ModuleCat.extendScalars φ)
          (representedStalkBaseChangeMap_comp x).symm) ≪≫
        ModuleCat.restrictExtendScalarsCompIso (RingHom.id _) (representedStalkBaseChangeMap x)
          (representedZariskiFiberRingEquiv x) ≪≫
        Functor.isoWhiskerRight (ModuleCat.restrictScalarsId _) _ ≪≫ Functor.leftUnitor _)

/-- Naturality of `AlgebraicGeometry.Space.representedZariskiPullbackStalkIso`, componentwise. -/
theorem representedZariskiPullbackStalkIso_naturality
    {M N : (representedScheme B S hS T).Modules} (φ : M ⟶ N) :
    (DCAG.sheafModuleFiberOfCommRing (yonedaEtaleSitePoint x)
          (smallEtaleRingedTopos B S hS (representedSpace T)).O).map
        ((representedZariskiModulePullback B S hS T).map φ) ≫
      ((representedZariskiPullbackStalkIso x).app N).hom =
    ((representedZariskiPullbackStalkIso x).app M).hom ≫
      (ModuleCat.extendScalars (representedStalkBaseChangeMap x)).map
        ((DCAG.ModuleSkyscraper.modulesStalkFunctor
          (representedScheme B S hS T)
          (representedPoint x)).map φ) :=
  (representedZariskiPullbackStalkIso x).hom.naturality φ

/-- The stalk complex at `x̄` of `ε^*K` is the base change along `𝒪_{X, x} ⟶ 𝒪_{X, x̄}` of the stalk
complex of `K` at `x`. -/
def representedZariskiPullbackStalkComplexIso
    (K : CochainComplex (representedScheme B S hS T).Modules ℤ) :
    ((DCAG.sheafModuleFiberOfCommRing (yonedaEtaleSitePoint x)
          (smallEtaleRingedTopos B S hS (representedSpace T)).O).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
        (((representedZariskiModulePullback
          B S hS T).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) ≅
      ((ModuleCat.extendScalars (representedStalkBaseChangeMap x)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
        (((DCAG.ModuleSkyscraper.modulesStalkFunctor
          (representedScheme B S hS T)
          (representedPoint x)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ (representedZariskiPullbackStalkIso x).app (K.X i))
    (fun i j _ ↦ (representedZariskiPullbackStalkIso_naturality x (K.d i j)).symm)

end AlgebraicGeometry.Space
