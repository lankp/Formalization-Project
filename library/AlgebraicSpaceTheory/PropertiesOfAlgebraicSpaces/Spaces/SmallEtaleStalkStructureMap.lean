/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleStalkStructureMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.ModuleStalkFunctor
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatEtaleLocalRing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleInverseImageStalkRing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapChart

/-!
# The map of structure sheaves on stalks

Let $f : X → Y$ be a morphism of algebraic spaces over $S$, $x$ a geometric point of $X$ and $y$ its
image in $Y$. The homomorphism $𝒪_{Y,y} → (f^{-1}𝒪_Y)_x → 𝒪_{X,x}$ of stalks on the small étale
sites is the one of étale local rings induced by $f$.

## Main definitions

* `AlgebraicGeometry.Space.stalkStructureMap`: the homomorphism $𝒪_{Y,y} → 𝒪_{X,x}$.

## Main results

* `AlgebraicGeometry.Space.stalkStructureMap_toPresheafFiber`: the homomorphism sends the germ of a
  function on a chart of $Y$ to the germ of its pullback to a chart of $X$.
* `AlgebraicGeometry.Space.stalkStructureMapAsEtaleLocalRingMap_eq`: it is the homomorphism of étale
  local rings.

## References

* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 04K2](https://stacks.math.columbia.edu/tag/04K2)
* [Stacks Project, Tag 04NG](https://stacks.math.columbia.edu/tag/04NG)
* [Stacks Project, Tag 05VQ](https://stacks.math.columbia.edu/tag/05VQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology Opposite

universe u

namespace CategoryTheory.Adjunction

variable {C : Type*} {D : Type*} [Category C] [Category D]

/-- An isomorphism `β` of right adjoints and the corresponding isomorphism of left adjoints are
compatible with the bijections of morphisms. -/
theorem mate_homEquiv {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (β : R₁ ≅ R₂) {A : C} {M : D} (k : L₁.obj A ⟶ M) :
    adj₂.homEquiv A M (((conjugateIsoEquiv adj₁ adj₂).symm β).hom.app A ≫ k) =
      adj₁.homEquiv A M k ≫ β.hom.app M := by
  rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    conjugateIsoEquiv_symm_apply_hom, ← unit_conjugateEquiv_symm, Category.assoc,
    ← β.hom.naturality, ← Category.assoc]
  rfl

/-- A condition for a morphism out of $P(F(A))$ to be adjoint to a given one, for an isomorphism of
$Q ⋙ G$ with a right adjoint $T$. -/
theorem conjugate_comp {E : Type*} [Category E] {F : C ⥤ D} {G : D ⥤ C} {P : D ⥤ E} {Q : E ⥤ D}
    {R : C ⥤ E} {T : E ⥤ C} (adjF : F ⊣ G) (adjP : P ⊣ Q) (adjR : R ⊣ T) (β : Q ⋙ G ≅ T)
    {A : C} {B : D} {M : E} (k : A ⟶ G.obj B) (a : P.obj B ⟶ M) (b : R.obj A ⟶ M)
    (h : k ≫ G.map (adjP.homEquiv B M a) ≫ β.hom.app M = adjR.homEquiv A M b) :
    ((conjugateIsoEquiv (adjF.comp adjP) adjR).symm β).hom.app A ≫
        P.map ((adjF.homEquiv A B).symm k) ≫ a = b := by
  apply (adjR.homEquiv A M).injective
  rw [mate_homEquiv, Adjunction.comp_homEquiv]
  change adjF.homEquiv A (Q.obj M)
    (adjP.homEquiv (F.obj A) M (P.map ((adjF.homEquiv A B).symm k) ≫ a)) ≫
      β.hom.app M = adjR.homEquiv A M b
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    Equiv.apply_symm_apply, Category.assoc]
  exact h

end CategoryTheory.Adjunction

namespace CategoryTheory.GrothendieckTopology.Point

variable {C : Type*} [Category C] {J : GrothendieckTopology C} (Φ : Point.{u} J)
  {A : Type*} [Category A] [Limits.HasProducts.{u} A] [Limits.HasColimitsOfSize.{u, u} A]

omit [Limits.HasColimitsOfSize.{u, u} A] in
/-- The restriction maps of a skyscraper presheaf permute the factors: the factor at `w` goes to the
one at the image of `w`. -/
theorem skyscraperPresheaf_map_π {U V : C} (k : U ⟶ V) (M : A) (w : Φ.fiber.obj U) :
    (Φ.skyscraperPresheaf M).map k.op ≫ Limits.Pi.π (fun _ : Φ.fiber.obj U ↦ M) w =
      Limits.Pi.π (fun _ : Φ.fiber.obj V ↦ M) (Φ.fiber.map k w) :=
  (Limits.Pi.map'_comp_π _ _ w).trans (Category.comp_id _)

/-- The unit of the skyscraper adjunction takes germs. -/
theorem skyscraperSheafAdjunction_unit_π (F : Sheaf J A) (U : C) (w : Φ.fiber.obj U) :
    (Φ.skyscraperSheafAdjunction.homEquiv F (Φ.sheafFiber.obj F) (𝟙 _)).hom.app (op U) ≫
        Limits.Pi.π (fun _ : Φ.fiber.obj U ↦ Φ.sheafFiber.obj F) w =
      Φ.toPresheafFiber U w F.obj := by
  have h1 : (Φ.skyscraperSheafAdjunction.homEquiv F (Φ.sheafFiber.obj F) (𝟙 _)).hom =
      Φ.skyscraperPresheafHomEquiv (𝟙 (Φ.sheafFiber.obj F)) :=
    skyscraperSheafAdjunction_homEquiv_apply_hom Φ (𝟙 _)
  rw [h1]
  exact (skyscraperPresheafHomEquiv_app_π Φ (𝟙 _) U w).trans (Category.comp_id _)

/-- The morphism out of the fibre adjoint to a morphism `c` into a skyscraper sheaf has on germs the
values of the components of `c`. -/
theorem toPresheafFiber_comp_skyscraperSheafAdjunction_homEquiv_symm (F : Sheaf J A) (M : A)
    (c : F ⟶ Φ.skyscraperSheafFunctor.obj M) (U : C) (w : Φ.fiber.obj U) :
    Φ.toPresheafFiber U w F.obj ≫ (Φ.skyscraperSheafAdjunction.homEquiv F M).symm c =
      c.hom.app (op U) ≫ Limits.Pi.π (fun _ : Φ.fiber.obj U ↦ M) w := by
  have h1 : (Φ.skyscraperSheafAdjunction.homEquiv F M).symm c =
      Φ.skyscraperPresheafHomEquiv.symm c.hom :=
    skyscraperSheafAdjunction_homEquiv_symm_apply Φ c
  rw [h1]
  exact toPresheafFiber_skyscraperPresheafHomEquiv_symm Φ c.hom U w

end CategoryTheory.GrothendieckTopology.Point

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-! ### Maps out of the structure sheaf on charts -/

/-- The case of `AlgebraicGeometry.Space.chartCorrespondence_postcomp` in which $F$ is the
restriction of a sheaf on the site of algebraic spaces étale over $X$. -/
private theorem chartCorrespondence_postcomp_aux
    (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (G : Sheaf (SmallEtale.topology B S hS Y.1) (Type u))
    (H₀ H : Sheaf (SpacesEtale.topology B S hS X) (Type u))
    (i : F ≅ (smallEtaleComparisonRestriction B S hS X).obj H₀) (b : H₀ ⟶ H)
    (ξ : FMap B S hS X.1 Y.1 f.hom F.obj G.obj)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (h : (comparisonFunctor B S hS X).obj d.U ⟶ chartBaseChange B S hS f d.V)
    (hh : HEq (((SpacesEtale.toSpaces B S hS X).map h) ≫
        (spacesBaseChange B S hS f).projection.app
          ((comparisonFunctor B S hS Y).obj d.V)).hom
      (yoneda.map d.g))
    (s : G.obj.obj (op d.V)) :
    (i.hom ≫ (smallEtaleComparisonRestriction B S hS X).map b).hom.app (op d.U) (ξ.app d s) =
      H.obj.map h.op
        ((fMapEquivPushforwardHomRingUniverse B S hS f F G ξ ≫
          (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward.map
            (i.hom ≫ (smallEtaleComparisonRestriction B S hS X).map b) ≫
          (smallEtaleRingedToposHomPushforwardIso B S hS f).hom.app H).hom.app (op d.V) s) := by
  have hc := fMapEquivPushforwardHomRingUniverse_chart B S hS f F G H₀ i ξ d h hh s
  have hnat := NatTrans.naturality_apply b.hom h.op
    ((fMapEquivPushforwardHomRingUniverse B S hS f F G ξ ≫
      (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward.map i.hom ≫
      (smallEtaleRingedToposHomPushforwardIso B S hS f).hom.app H₀).hom.app (op d.V) s)
  refine (congrArg (b.hom.app (op ((comparisonFunctor B S hS X).obj d.U))) hc).trans
    (hnat.trans (congrArg (H.obj.map h.op) ?_))
  rw [CategoryTheory.Functor.map_comp, Category.assoc]
  exact congrArg (fun k ↦ (fMapEquivPushforwardHomRingUniverse B S hS f F G ξ ≫
      (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward.map i.hom ≫ k).hom.app
        (op d.V) s)
    ((smallEtaleRingedToposHomPushforwardIso B S hS f).hom.naturality b).symm

/-- Let `ξ` be an $f$-map from $G$ to $F$ and `a` a map from $F$ to a sheaf $H$. On a commutative
square of étale charts over $f$, the composite of `ξ` and `a` is the restriction of the
corresponding map $G → f_*H$. -/
theorem chartCorrespondence_postcomp
    (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (G : Sheaf (SmallEtale.topology B S hS Y.1) (Type u))
    (H : Sheaf (SpacesEtale.topology B S hS X) (Type u))
    (a : F ⟶ (smallEtaleComparisonRestriction B S hS X).obj H)
    (ξ : FMap B S hS X.1 Y.1 f.hom F.obj G.obj)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (h : (comparisonFunctor B S hS X).obj d.U ⟶ chartBaseChange B S hS f d.V)
    (hh : HEq (((SpacesEtale.toSpaces B S hS X).map h) ≫
        (spacesBaseChange B S hS f).projection.app
          ((comparisonFunctor B S hS Y).obj d.V)).hom
      (yoneda.map d.g))
    (s : G.obj.obj (op d.V)) :
    a.hom.app (op d.U) (ξ.app d s) =
      H.obj.map h.op
        ((fMapEquivPushforwardHomRingUniverse B S hS f F G ξ ≫
          (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward.map a ≫
          (smallEtaleRingedToposHomPushforwardIso B S hS f).hom.app H).hom.app (op d.V) s) := by
  obtain ⟨H₀, i, b, rfl⟩ :
      ∃ (H₀ : Sheaf (SpacesEtale.topology B S hS X) (Type u))
        (i : F ≅ (smallEtaleComparisonRestriction B S hS X).obj H₀) (b : H₀ ⟶ H),
        i.hom ≫ (smallEtaleComparisonRestriction B S hS X).map b = a := by
    refine ⟨(smallEtaleComparisonRestriction B S hS X).objPreimage F,
      ((smallEtaleComparisonRestriction B S hS X).objObjPreimageIso F).symm,
      (smallEtaleComparisonRestriction B S hS X).preimage
        (((smallEtaleComparisonRestriction B S hS X).objObjPreimageIso F).symm.inv ≫ a), ?_⟩
    rw [(smallEtaleComparisonRestriction B S hS X).map_preimage, Iso.hom_inv_id_assoc]
  exact chartCorrespondence_postcomp_aux B S hS f F G H₀ H i b ξ d h hh s

/-- Let `a` be a map from $𝒪_X$ to a sheaf of sets $H$. On a commutative square of étale charts over
$f$, the composite of $f^♯$ and $f_*a$ is the pullback of functions followed by `a`. -/
theorem structureSetHom_postcomp_chart
    (H : Sheaf (SpacesEtale.topology B S hS X) (Type u))
    (a : (smallEtaleRingedTopos B S hS X).forgetRing.obj (smallEtaleRingedTopos B S hS X).O ⟶
      (smallEtaleComparisonRestriction B S hS X).obj H)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (h : (comparisonFunctor B S hS X).obj d.U ⟶ chartBaseChange B S hS f d.V)
    (hh : HEq (((SpacesEtale.toSpaces B S hS X).map h) ≫
        (spacesBaseChange B S hS f).projection.app
          ((comparisonFunctor B S hS Y).obj d.V)).hom
      (yoneda.map d.g))
    (s : ((smallEtaleRingedTopos B S hS Y).forgetRing.obj
      (smallEtaleRingedTopos B S hS Y).O).obj.obj (op d.V)) :
    H.obj.map h.op
        (((smallEtaleRingedTopos B S hS Y).forgetRing.map
            (smallEtaleRingedToposHom B S hS f).fSharp ≫
          (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward.map a ≫
          (smallEtaleRingedToposHomPushforwardIso B S hS f).hom.app H).hom.app (op d.V) s) =
      a.hom.app (op d.U) (Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map d.g)) s) := by
  have hc := chartCorrespondence_postcomp B S hS f _ _ H a
    ((fMapEquivPushforwardHomRingUniverse B S hS f
        ((smallEtaleRingedTopos B S hS X).forgetRing.obj (smallEtaleRingedTopos B S hS X).O)
        ((smallEtaleRingedTopos B S hS Y).forgetRing.obj
          (smallEtaleRingedTopos B S hS Y).O)).symm
      ((smallEtaleRingedTopos B S hS Y).forgetRing.map
        (smallEtaleRingedToposHom B S hS f).fSharp))
    d h hh s
  have he : fMapEquivPushforwardHomRingUniverse B S hS f
        ((smallEtaleRingedTopos B S hS X).forgetRing.obj (smallEtaleRingedTopos B S hS X).O)
        ((smallEtaleRingedTopos B S hS Y).forgetRing.obj (smallEtaleRingedTopos B S hS Y).O)
      ((fMapEquivPushforwardHomRingUniverse B S hS f _ _).symm
        ((smallEtaleRingedTopos B S hS Y).forgetRing.map
          (smallEtaleRingedToposHom B S hS f).fSharp)) = _ :=
    Equiv.apply_symm_apply _ _
  rw [he] at hc
  exact hc.symm.trans
    (congrArg (a.hom.app (op d.U)) (smallEtaleRingedToposHom_chart B S hS f d s))

/-- Let `α` be a homomorphism from $𝒪_X$ to a sheaf of rings $H$. On a commutative square of étale
charts over $f$, the composite of $f^♯$ and $f_*α$ is the pullback of functions followed by `α`. -/
theorem structureSheafHom_postcomp_chart
    (H : Sheaf (SpacesEtale.topology B S hS X) CommRingCat.{u})
    (α : (smallEtaleRingedTopos B S hS X).O ⟶
      ((comparisonFunctor B S hS X).sheafPushforwardContinuous CommRingCat.{u}
        (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X)).obj H)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (h : (comparisonFunctor B S hS X).obj d.U ⟶ chartBaseChange B S hS f d.V)
    (hh : HEq (((SpacesEtale.toSpaces B S hS X).map h) ≫
        (spacesBaseChange B S hS f).projection.app
          ((comparisonFunctor B S hS Y).obj d.V)).hom
      (yoneda.map d.g))
    (s : ((smallEtaleRingedTopos B S hS Y).forgetRing.obj
      (smallEtaleRingedTopos B S hS Y).O).obj.obj (op d.V)) :
    letI := (spacesBaseChange_isMorphismOfSites B S hS f).isContinuous
    H.obj.map h.op
        (((smallEtaleRingedToposHom B S hS f).fSharp ≫
          (smallEtaleRingedToposHom B S hS f).toToposHom.pushforwardRing.map α ≫
          (smallEtaleRingedToposHomPushforwardRing B S hS f).hom.app H).hom.app (op d.V) s) =
      α.hom.app (op d.U) (Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map d.g)) s) := by
  have := (spacesBaseChange_isMorphismOfSites B S hS f).isContinuous
  have h1 : (sheafCompose (SmallEtale.topology B S hS Y.1) (forget CommRingCat.{u})).map
        ((smallEtaleRingedToposHom B S hS f).toToposHom.pushforwardRing.map α) =
      (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward.map
        ((smallEtaleRingedTopos B S hS X).forgetRing.map α) :=
    MorphismOfTopoi.pushforwardRing_map_forget _ α
  have h2 := smallEtaleRingedToposHomPushforwardRing_forget B S hS f H
  refine Eq.trans (congrArg (H.obj.map h.op) ?_) (structureSetHom_postcomp_chart B S hS f
    (DCAG.underlyingRingSheaf (SpacesEtale.topology B S hS X) H)
    ((smallEtaleRingedTopos B S hS X).forgetRing.map α) d h hh s)
  refine Eq.trans (congrArg (fun k ↦ k.hom.app (op d.V)
      (((smallEtaleRingedToposHom B S hS f).toToposHom.pushforwardRing.map α).hom.app (op d.V)
        ((smallEtaleRingedToposHom B S hS f).fSharp.hom.app (op d.V) s))) h2) ?_
  exact congrArg (fun w ↦ ((smallEtaleRingedToposHomPushforwardIso B S hS f).hom.app
      (DCAG.underlyingRingSheaf (SpacesEtale.topology B S hS X) H)).hom.app (op d.V) w)
    (congrArg (fun k ↦ k.hom.app (op d.V)
      ((smallEtaleRingedToposHom B S hS f).fSharp.hom.app (op d.V) s)) h1)

/-! ### The homomorphism of stalks -/

variable (x : GeometricPoint B S hS X.1)

/-- The factors of the isomorphism from the direct image of the skyscraper sheaf at $x$ to the
skyscraper sheaf at $y$: a lift of $y$ to $V$ corresponds to a lift of $x$ to $X ×_Y V$. -/
theorem smallEtaleSkyscraperRingIso_hom_app_π (M : CommRingCat.{u})
    (V : SmallEtale B S hS Y.1)
    (q : (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2).fiber.obj V) :
    ((smallEtaleSkyscraperRingIso B S hS f x).hom.app M).hom.app (op V) ≫
        Pi.π (fun _ : (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2).fiber.obj V ↦
          M) q =
      ((smallEtaleRingedToposHomPushforwardRing B S hS f).hom.app
            ((spacesEtaleSitePoint x).skyscraperSheafFunctor.obj M)).hom.app (op V) ≫
        Pi.π (fun _ : (spacesEtaleSitePoint x).fiber.obj (chartBaseChange B S hS f V) ↦ M)
          ((spacesBaseChangeFiberIso B S hS f x).inv.app
            ((comparisonFunctor B S hS Y).obj V) q) := by
  have := (spacesBaseChange_isMorphismOfSites B S hS f).isContinuous
  have hπ := spacesBaseChangeSkyscraperRingIso_hom_app_π B S hS f x M
    ((comparisonFunctor B S hS Y).obj V) q
  have hβ : (smallEtaleSkyscraperRingIso B S hS f x).hom.app M =
      (smallEtaleRingedToposHomPushforwardRing B S hS f).hom.app
          ((spacesEtaleSitePoint x).skyscraperSheafFunctor.obj M) ≫
        ((comparisonFunctor B S hS Y).sheafPushforwardContinuous CommRingCat.{u}
            (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS Y)).map
          ((spacesBaseChangeSkyscraperRingIso B S hS f x).hom.app M) := by
    have h0 : (smallEtaleSkyscraperRingIso B S hS f x).hom.app M =
        (smallEtaleRingedToposHom B S hS f).toToposHom.pushforwardRing.map
              (𝟙 (((etaleSitePoint B S hS X.1 x X.2).skyscraperSheafFunctor
                (A := CommRingCat.{u})).obj M)) ≫
            𝟙 _ ≫
            (smallEtaleRingedToposHomPushforwardRing B S hS f).hom.app
              ((spacesEtaleSitePoint x).skyscraperSheafFunctor.obj M) ≫
            𝟙 _ ≫
            ((comparisonFunctor B S hS Y).sheafPushforwardContinuous CommRingCat.{u}
                (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS Y)).map
              ((spacesBaseChangeSkyscraperRingIso B S hS f x).hom.app M) ≫ 𝟙 _ := rfl
    rw [h0, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp,
      Category.id_comp, Category.comp_id]
    rfl
  rw [hβ, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  exact (Category.assoc _ _ _).trans (congrArg (fun m ↦
    ((smallEtaleRingedToposHomPushforwardRing B S hS f).hom.app
      ((spacesEtaleSitePoint x).skyscraperSheafFunctor.obj M)).hom.app (op V) ≫ m) hπ)

/-- The stalk $𝒪_{X,x}$ of the structure sheaf at a geometric point. -/
abbrev geometricStalkRing : CommRingCat.{u} :=
  ((etaleSitePoint B S hS X.1 x X.2).sheafFiber (A := CommRingCat.{u})).obj
    (smallEtaleRingedTopos B S hS X).O

/-- The homomorphism from $𝒪_X$ to the skyscraper sheaf at $x$ with value $𝒪_{X,x}$ that takes germs
at $x$. -/
abbrev stalkSkyscraperUnit :
    (smallEtaleRingedTopos B S hS X).O ⟶
      (etaleSitePoint B S hS X.1 x X.2).skyscraperSheafFunctor.obj
        (geometricStalkRing B S hS x) :=
  ((etaleSitePoint B S hS X.1 x X.2).skyscraperSheafAdjunction (A := CommRingCat.{u})).homEquiv
    (smallEtaleRingedTopos B S hS X).O (geometricStalkRing B S hS x) (𝟙 _)

/-- The skyscraper sheaf at $x$ with value $𝒪_{X,x}$ on the site of algebraic spaces étale over $X$.
-/
abbrev stalkSkyscraperSheaf : Sheaf (SpacesEtale.topology B S hS X) CommRingCat.{u} :=
  (spacesEtaleSitePoint x).skyscraperSheafFunctor.obj (geometricStalkRing B S hS x)

/-- The homomorphism from $𝒪_Y$ to the skyscraper sheaf at $y$ with value $𝒪_{X,x}$: $f^♯$, followed
by the direct image of taking germs at $x$. -/
abbrev stalkStructureSkyscraperHom :
    (smallEtaleRingedTopos B S hS Y).O ⟶
      (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2).skyscraperSheafFunctor.obj
        (geometricStalkRing B S hS x) :=
  (smallEtaleRingedToposHom B S hS f).fSharp ≫
    (smallEtaleRingedToposHom B S hS f).toToposHom.pushforwardRing.map
      (stalkSkyscraperUnit B S hS x) ≫
    (smallEtaleSkyscraperRingIso B S hS f x).hom.app (geometricStalkRing B S hS x)

/-- The homomorphism $𝒪_{Y,y} → (f^{-1}𝒪_Y)_x → 𝒪_{X,x}$ of stalks at a geometric point $x$ and its
image $y$. -/
def stalkStructureMap :
    ((etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2).sheafFiber
        (A := CommRingCat.{u})).obj (smallEtaleRingedTopos B S hS Y).O ⟶
      ((etaleSitePoint B S hS X.1 x X.2).sheafFiber (A := CommRingCat.{u})).obj
        (smallEtaleRingedTopos B S hS X).O :=
  (smallEtaleInverseImageFiberRingIso B S hS f x).hom.app (smallEtaleRingedTopos B S hS Y).O ≫
    ((etaleSitePoint B S hS X.1 x X.2).sheafFiber (A := CommRingCat.{u})).map
      (smallEtaleRingedToposHom B S hS f).fSharpInverseImage

/-- The homomorphism $𝒪_{Y,y} → 𝒪_{X,x}$ is adjoint to the homomorphism from $𝒪_Y$ to the skyscraper
sheaf at $y$ with value $𝒪_{X,x}$. -/
theorem stalkStructureMap_eq :
    stalkStructureMap B S hS f x =
      (((etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2).skyscraperSheafAdjunction
            (A := CommRingCat.{u})).homEquiv (smallEtaleRingedTopos B S hS Y).O
          (geometricStalkRing B S hS x)).symm
        (stalkStructureSkyscraperHom B S hS f x) := by
  refine Eq.trans (congrArg
    (fun m ↦ (smallEtaleInverseImageFiberRingIso B S hS f x).hom.app
      (smallEtaleRingedTopos B S hS Y).O ≫ m) (Category.comp_id _).symm) ?_
  exact Adjunction.conjugate_comp (smallEtaleRingedToposHom B S hS f).toToposHom.ringAdjunction
    ((etaleSitePoint B S hS X.1 x X.2).skyscraperSheafAdjunction (A := CommRingCat.{u}))
    ((etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2).skyscraperSheafAdjunction
      (A := CommRingCat.{u}))
    (smallEtaleSkyscraperRingIso B S hS f x) (smallEtaleRingedToposHom B S hS f).fSharp (𝟙 _) _
    (Equiv.apply_symm_apply _ _).symm

/-- On a commutative square of étale charts over $f$ with compatible lifts `p` of $x$ and `q` of
$y$, the lift of $x$ to $X ×_Y V$ given by `q` is the image of `p`. -/
theorem spacesBaseChangeFiberIso_inv_app (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (p : GeometricFiber B S hS X.1 x d.U)
    (q : GeometricFiber B S hS Y.1 (geometricPointMap f.hom x) d.V) (hpq : p.1 ≫ d.g = q.1) :
    (spacesBaseChangeFiberIso B S hS f x).inv.app ((comparisonFunctor B S hS Y).obj d.V) q =
      (spacesGeometricFiber x).map (baseChangeArrowOfChartDiagram B S hS f d) p := by
  have hmap : (spacesBaseChangeFiberMap B S hS f x).app
      ((comparisonFunctor B S hS Y).obj d.V)
      ((spacesGeometricFiber x).map (baseChangeArrowOfChartDiagram B S hS f d) p) = q := by
    refine Subtype.ext ?_
    change ((SpacesEtale.toSpaces B S hS X).map (baseChangeArrowOfChartDiagram B S hS f d) ≫
      (spacesBaseChange B S hS f).projection.app
        ((comparisonFunctor B S hS Y).obj d.V)).hom.app (op x.val.siteObject) p.1 = q.1
    rw [yoneda_map_baseChangeArrowOfChartDiagram]
    exact hpq
  conv_lhs => rw [← hmap]
  exact ConcreteCategory.congr_hom ((spacesBaseChangeFiberIso B S hS f x).hom_inv_id_app
    ((comparisonFunctor B S hS Y).obj d.V)) _

/-- The homomorphism $𝒪_{Y,y} → 𝒪_{X,x}$ sends the germ of a function on a chart of $Y$ to the germ
of its pullback to a chart of $X$. -/
theorem stalkStructureMap_toPresheafFiber (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (p : GeometricFiber B S hS X.1 x d.U)
    (q : GeometricFiber B S hS Y.1 (geometricPointMap f.hom x) d.V) (hpq : p.1 ≫ d.g = q.1)
    (s : (structurePresheaf B S hS Y.1).obj (op d.V)) :
    stalkStructureMap B S hS f x
        ((etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2).toPresheafFiber d.V q
          (smallEtaleRingedTopos B S hS Y).O.obj s) =
      (etaleSitePoint B S hS X.1 x X.2).toPresheafFiber d.U p
        (smallEtaleRingedTopos B S hS X).O.obj
        (Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map d.g)) s) := by
  have := (spacesBaseChange_isMorphismOfSites B S hS f).isContinuous
  have hgerm : (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2).toPresheafFiber d.V q
        (smallEtaleRingedTopos B S hS Y).O.obj ≫ stalkStructureMap B S hS f x =
      (stalkStructureSkyscraperHom B S hS f x).hom.app (op d.V) ≫
        Pi.π (fun _ : GeometricFiber B S hS Y.1 (geometricPointMap f.hom x) d.V ↦
          geometricStalkRing B S hS x) q := by
    rw [stalkStructureMap_eq]
    exact Point.toPresheafFiber_comp_skyscraperSheafAdjunction_homEquiv_symm
      (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2)
      (smallEtaleRingedTopos B S hS Y).O (geometricStalkRing B S hS x)
      (stalkStructureSkyscraperHom B S hS f x) d.V q
  refine Eq.trans (ConcreteCategory.congr_hom hgerm s) ?_
  refine Eq.trans (ConcreteCategory.congr_hom
    (smallEtaleSkyscraperRingIso_hom_app_π B S hS f x (geometricStalkRing B S hS x) d.V q)
    (((smallEtaleRingedToposHom B S hS f).toToposHom.pushforwardRing.map
        (stalkSkyscraperUnit B S hS x)).hom.app (op d.V)
      ((smallEtaleRingedToposHom B S hS f).fSharp.hom.app (op d.V) s))) ?_
  rw [spacesBaseChangeFiberIso_inv_app B S hS f x d p q hpq]
  refine Eq.trans (ConcreteCategory.congr_hom (Point.skyscraperPresheaf_map_π
    (spacesEtaleSitePoint x) (baseChangeArrowOfChartDiagram B S hS f d)
    (geometricStalkRing B S hS x) p) _).symm ?_
  refine Eq.trans (congrArg (fun z ↦
    Pi.π (fun _ : GeometricFiber B S hS X.1 x d.U ↦ geometricStalkRing B S hS x) p z)
    (structureSheafHom_postcomp_chart B S hS f (stalkSkyscraperSheaf B S hS x)
      (stalkSkyscraperUnit B S hS x) d (baseChangeArrowOfChartDiagram B S hS f d)
      (heq_of_eq (yoneda_map_baseChangeArrowOfChartDiagram B S hS f d)) s)) ?_
  exact ConcreteCategory.congr_hom (Point.skyscraperSheafAdjunction_unit_π
    (etaleSitePoint B S hS X.1 x X.2) (smallEtaleRingedTopos B S hS X).O d.U p)
    (Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map d.g)) s)

/-- Read on étale local rings, the homomorphism $𝒪_{Y,y} → 𝒪_{X,x}$ pulls back germs along every
commutative square of étale charts over $f$. -/
theorem isEtaleLocalRingMap_stalkStructureMap :
    IsEtaleLocalRingMap f.hom x
      (((pointStalkRingEquiv B S hS X x).toRingHom.comp
          (stalkStructureMap B S hS f x).hom).comp
        (pointStalkRingEquiv B S hS Y (geometricPointMap f.hom x)).symm.toRingHom) := by
  intro U V g hcomm hpoint
  refine RingHom.ext fun s ↦ ?_
  have hX := pointStalkRingEquiv_germ_neighborhood B S hS X x U
    (Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map g)) s)
  have hY := pointStalkRingEquiv_germ_neighborhood B S hS Y (geometricPointMap f.hom x) V s
  have hg := stalkStructureMap_toPresheafFiber B S hS f x ⟨U.chart, V.chart, g, hcomm⟩
    (⟨U.point, U.point_comp⟩ : GeometricFiber B S hS X.1 x U.chart)
    (⟨V.point, V.point_comp⟩ :
      GeometricFiber B S hS Y.1 (geometricPointMap f.hom x) V.chart) hpoint s
  have hY' : (pointStalkRingEquiv B S hS Y (geometricPointMap f.hom x)).symm
      (etaleLocalRingGerm B S hS Y.1 (geometricPointMap f.hom x) (op V) s) =
      (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2).toPresheafFiber V.chart
        ⟨V.point, V.point_comp⟩ (smallEtaleRingedTopos B S hS Y).O.obj s := by
    rw [← hY]
    exact (pointStalkRingEquiv B S hS Y (geometricPointMap f.hom x)).symm_apply_apply _
  refine Eq.trans hX.symm (Eq.trans (congrArg (pointStalkRingEquiv B S hS X x) hg.symm) ?_)
  exact congrArg (fun z ↦ pointStalkRingEquiv B S hS X x ((stalkStructureMap B S hS f x).hom z))
    hY'.symm

/-- Read on étale local rings, the homomorphism $𝒪_{Y,y} → 𝒪_{X,x}$ is the one induced by $f$. -/
theorem stalkStructureMapAsEtaleLocalRingMap_eq :
    (((pointStalkRingEquiv B S hS X x).toRingHom.comp
          (stalkStructureMap B S hS f x).hom).comp
        (pointStalkRingEquiv B S hS Y (geometricPointMap f.hom x)).symm.toRingHom) =
      etaleLocalRingMap X.2 f.hom x :=
  (existsUnique_etaleLocalRingMap X.2 f.hom x).unique
    (isEtaleLocalRingMap_stalkStructureMap B S hS f x)
    (etaleLocalRingMap_isEtaleLocalRingMap X.2 f.hom x)

end AlgebraicGeometry.Space

end
