/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/RightDerivedCoEdge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.Refinements
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Preliminaries.DerivedCategories.RightDerivedEdge

/-!
# The second edge morphism of a composite of right derived functors

Let `P : A ⥤ B` and `Q : B ⥤ D` be additive functors of abelian categories with enough injectives,
such that `P` preserves injective objects and `Q` is left exact. There is a natural morphism
`Rⁿ(P ⋙ Q)(X) ⟶ Q(RⁿP(X))`. It is the edge morphism `Hⁿ ⟶ E₂^{0,n}` of the Grothendieck spectral
sequence.

## Main definitions

* `DCAG.Cohomology.RightDerivedCoEdge.mapCycles`: the morphism `Q(Zⁿ(C)) ⟶ Zⁿ(Q(C))`, an isomorphism
  if `Q` is left exact.
* `DCAG.Cohomology.RightDerivedCoEdge.homologyToMapHomology`: the morphism `Hⁿ(Q(C)) ⟶ Q(Hⁿ(C))` for
  a left exact functor `Q`.
* `DCAG.Cohomology.RightDerivedCoEdge.secondEdge`: the natural transformation
  `(P ⋙ Q).rightDerived n ⟶ P.rightDerived n ⋙ Q`.

## Main results

* `DCAG.Cohomology.RightDerivedCoEdge.secondEdge_app_eq`: the morphism in terms of an injective
  resolution.
* `DCAG.Cohomology.RightDerivedCoEdge.edge_comp_secondEdge`: the composite
  `RⁿQ(P(X)) ⟶ Rⁿ(P ⋙ Q)(X) ⟶ Q(RⁿP(X))` is zero for `n > 0`.
* `DCAG.Cohomology.RightDerivedCoEdge.mono_edge_app_one`: if `P` is left exact, then
  `R¹Q(P(X)) ⟶ R¹(P ⋙ Q)(X)` is a monomorphism.

## References

* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
* [Stacks Project, Tag 01F2](https://stacks.math.columbia.edu/tag/01F2)
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace DCAG.Cohomology.RightDerivedCoEdge

variable {ι : Type w} {c : ComplexShape ι}
  {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B]
  {D : Type u₃} [Category.{v₃} D] [Abelian D]

omit [Abelian D] in
/-- If `a ≫ b ≫ c = e`, then `a ≫ b ≫ c ≫ d = e ≫ d`. -/
theorem comp_comp_comp_eq {W X Y Z T : D} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) (d : Z ⟶ T)
    (e : W ⟶ Z) (h : a ≫ b ≫ c = e) : a ≫ b ≫ c ≫ d = e ≫ d := by
  rw [← h]
  simp only [Category.assoc]

/-- If `c ≫ g = u ≫ v` and `b ≫ u = 0`, then `(a ≫ b ≫ c) ≫ g = 0`. -/
theorem comp_eq_zero_of_mid {V W X Y Z T : D} (a : V ⟶ W) (b : W ⟶ X) (c : X ⟶ Y) (g : Y ⟶ Z)
    (u : X ⟶ T) (v : T ⟶ Z) (hcg : c ≫ g = u ≫ v) (hbu : b ≫ u = 0) :
    (a ≫ b ≫ c) ≫ g = 0 := by
  rw [Category.assoc, Category.assoc, hcg, ← Category.assoc b u v, hbu, zero_comp, comp_zero]

section Cycles

variable (Q : B ⥤ D) [Q.Additive]

/-- The morphism `Q(Zⁱ(C)) ⟶ Zⁱ(Q(C))` for an additive functor `Q`. -/
def mapCycles (C : HomologicalComplex B c) (i : ι) :
    Q.obj (C.cycles i) ⟶
      ((Q.mapHomologicalComplex c).obj C).cycles i :=
  HomologicalComplex.liftCycles _ (Q.map (C.iCycles i)) (c.next i) rfl (by
    change Q.map (C.iCycles i) ≫ Q.map (C.d i (c.next i)) = 0
    rw [← Q.map_comp, C.iCycles_d, Q.map_zero])

/-- The composite of `mapCycles` and the inclusion of the cycles is `Q` of the inclusion of the
cycles. -/
@[reassoc (attr := simp)]
lemma mapCycles_i (C : HomologicalComplex B c) (i : ι) :
    mapCycles Q C i ≫ ((Q.mapHomologicalComplex c).obj C).iCycles i =
      Q.map (C.iCycles i) :=
  HomologicalComplex.liftCycles_i _ _ _ _ _

/-- The morphism `mapCycles` is natural in the complex. -/
@[reassoc]
lemma mapCycles_naturality {C C' : HomologicalComplex B c} (ψ : C ⟶ C') (i : ι) :
    Q.map (HomologicalComplex.cyclesMap ψ i) ≫ mapCycles Q C' i =
      mapCycles Q C i ≫ HomologicalComplex.cyclesMap
        ((Q.mapHomologicalComplex c).map ψ) i := by
  rw [← cancel_mono (((Q.mapHomologicalComplex c).obj C').iCycles i),
    Category.assoc, Category.assoc, mapCycles_i, HomologicalComplex.cyclesMap_i,
    mapCycles_i_assoc, ← Q.map_comp, HomologicalComplex.cyclesMap_i, Q.map_comp,
    Functor.mapHomologicalComplex_map_f]

/-- If `Q` is left exact, then `Q(Zⁱ(C)) ⟶ Zⁱ(Q(C))` is an isomorphism. -/
instance isIso_mapCycles [PreservesFiniteLimits Q] (C : HomologicalComplex B c) (i : ι) :
    IsIso (mapCycles Q C i) := by
  have h₁ : IsLimit ((KernelFork.ofι (C.iCycles i) (C.iCycles_d i (c.next i))).map Q) :=
    KernelFork.mapIsLimit _ (C.cyclesIsKernel i (c.next i) rfl) Q
  have hw : ((Q.mapHomologicalComplex c).obj C).iCycles i ≫
      Q.map (C.d i (c.next i)) = 0 :=
    ((Q.mapHomologicalComplex c).obj C).iCycles_d i (c.next i)
  have hlift : h₁.lift (KernelFork.ofι _ hw) ≫ Q.map (C.iCycles i) =
      ((Q.mapHomologicalComplex c).obj C).iCycles i :=
    Fork.IsLimit.lift_ι h₁
  refine ⟨h₁.lift (KernelFork.ofι _ hw), Fork.IsLimit.hom_ext h₁ ?_, ?_⟩
  · change (mapCycles Q C i ≫ _) ≫ Q.map (C.iCycles i) = 𝟙 _ ≫ Q.map (C.iCycles i)
    rw [Category.assoc, hlift, mapCycles_i, Category.id_comp]
  · rw [← cancel_mono (((Q.mapHomologicalComplex c).obj C).iCycles i),
      Category.assoc, mapCycles_i, hlift, Category.id_comp]

/-- The isomorphism `Q(Zⁱ(C)) ≅ Zⁱ(Q(C))` for a left exact functor `Q`. -/
def mapCyclesIso [PreservesFiniteLimits Q] (C : HomologicalComplex B c) (i : ι) :
    Q.obj (C.cycles i) ≅
      ((Q.mapHomologicalComplex c).obj C).cycles i :=
  asIso (mapCycles Q C i)

/-- The morphism of `mapCyclesIso` is `mapCycles`. -/
@[simp]
lemma mapCyclesIso_hom [PreservesFiniteLimits Q] (C : HomologicalComplex B c) (i : ι) :
    (mapCyclesIso Q C i).hom = mapCycles Q C i :=
  rfl

/-- The inverse of `mapCyclesIso` is natural in the complex. -/
@[reassoc]
lemma mapCyclesIso_inv_naturality [PreservesFiniteLimits Q] {C C' : HomologicalComplex B c}
    (ψ : C ⟶ C') (i : ι) :
    HomologicalComplex.cyclesMap ((Q.mapHomologicalComplex c).map ψ) i ≫
        (mapCyclesIso Q C' i).inv =
      (mapCyclesIso Q C i).inv ≫ Q.map (HomologicalComplex.cyclesMap ψ i) := by
  rw [← cancel_mono (mapCyclesIso Q C' i).hom, Category.assoc,
    (mapCyclesIso Q C' i).inv_hom_id, Category.comp_id, Category.assoc,
    mapCyclesIso_hom Q C' i, mapCycles_naturality, ← mapCyclesIso_hom Q C i,
    ← Category.assoc, (mapCyclesIso Q C i).inv_hom_id, Category.id_comp]

/-- The composite of `Q(C)ⁱ ⟶ Zʲ(Q(C))` and the inverse of `mapCyclesIso` is `Q` of `Cⁱ ⟶ Zʲ(C)`. -/
@[reassoc]
lemma toCycles_comp_mapCyclesIso_inv [PreservesFiniteLimits Q] (C : HomologicalComplex B c)
    (i j : ι) :
    ((Q.mapHomologicalComplex c).obj C).toCycles i j ≫
        (mapCyclesIso Q C j).inv = Q.map (C.toCycles i j) := by
  rw [Iso.comp_inv_eq, mapCyclesIso_hom,
    ← cancel_mono (((Q.mapHomologicalComplex c).obj C).iCycles j),
    Category.assoc, mapCycles_i, HomologicalComplex.toCycles_i, ← Q.map_comp,
    HomologicalComplex.toCycles_i, Functor.mapHomologicalComplex_obj_d]

end Cycles

section Homology

variable (Q : B ⥤ D) [Q.Additive] [PreservesFiniteLimits Q]

/-- The morphism `Hⁱ(Q(C)) ⟶ Q(Hⁱ(C))` for a left exact functor `Q`. -/
def homologyToMapHomology (C : HomologicalComplex B c) (i : ι) :
    ((Q.mapHomologicalComplex c).obj C).homology i ⟶ Q.obj (C.homology i) :=
  (((Q.mapHomologicalComplex c).obj C).homologyIsCokernel (c.prev i) i rfl).desc
    (CokernelCofork.ofπ ((mapCyclesIso Q C i).inv ≫ Q.map (C.homologyπ i)) (by
      rw [toCycles_comp_mapCyclesIso_inv_assoc, ← Q.map_comp,
        HomologicalComplex.toCycles_comp_homologyπ, Q.map_zero]))

/-- The morphism `homologyToMapHomology` is induced by `Q(Zⁱ(C)) ⟶ Q(Hⁱ(C))`. -/
@[reassoc]
lemma homologyπ_comp_homologyToMapHomology (C : HomologicalComplex B c) (i : ι) :
    ((Q.mapHomologicalComplex c).obj C).homologyπ i ≫
        homologyToMapHomology Q C i =
      (mapCyclesIso Q C i).inv ≫ Q.map (C.homologyπ i) :=
  Cofork.IsColimit.π_desc
    (((Q.mapHomologicalComplex c).obj C).homologyIsCokernel (c.prev i) i rfl)

/-- The composite `Q(Zⁱ(C)) ⟶ Zⁱ(Q(C)) ⟶ Hⁱ(Q(C)) ⟶ Q(Hⁱ(C))` is `Q` of the projection. -/
@[reassoc]
lemma mapCycles_comp_homologyπ_comp_homologyToMapHomology (C : HomologicalComplex B c) (i : ι) :
    mapCycles Q C i ≫ ((Q.mapHomologicalComplex c).obj C).homologyπ i ≫
        homologyToMapHomology Q C i = Q.map (C.homologyπ i) := by
  rw [homologyπ_comp_homologyToMapHomology, ← mapCyclesIso_hom, Iso.hom_inv_id_assoc]

/-- The morphism `homologyToMapHomology` is natural in the complex. -/
@[reassoc]
lemma homologyToMapHomology_naturality {C C' : HomologicalComplex B c} (ψ : C ⟶ C') (i : ι) :
    HomologicalComplex.homologyMap ((Q.mapHomologicalComplex c).map ψ) i ≫
        homologyToMapHomology Q C' i =
      homologyToMapHomology Q C i ≫ Q.map (HomologicalComplex.homologyMap ψ i) := by
  rw [← cancel_epi (((Q.mapHomologicalComplex c).obj C).homologyπ i),
    HomologicalComplex.homologyπ_naturality_assoc, homologyπ_comp_homologyToMapHomology,
    homologyπ_comp_homologyToMapHomology_assoc, mapCyclesIso_inv_naturality_assoc,
    ← Q.map_comp, ← Q.map_comp, HomologicalComplex.homologyπ_naturality]

/-- If `Q` is exact, then `Hⁱ(Q(C)) ⟶ Q(Hⁱ(C))` is an isomorphism. -/
instance isIso_homologyToMapHomology [PreservesFiniteColimits Q] (C : HomologicalComplex B c)
    (i : ι) : IsIso (homologyToMapHomology Q C i) := by
  have hc : IsColimit ((CokernelCofork.ofπ (C.homologyπ i)
      (C.toCycles_comp_homologyπ (c.prev i) i)).map Q) :=
    CokernelCofork.mapIsColimit _ (C.homologyIsCokernel (c.prev i) i rfl) Q
  have hzero : Q.map (C.toCycles (c.prev i) i) ≫
      mapCycles Q C i ≫ ((Q.mapHomologicalComplex c).obj C).homologyπ i = 0 := by
    rw [← toCycles_comp_mapCyclesIso_inv (Q := Q) (C := C) (i := c.prev i) (j := i),
      Category.assoc, ← mapCyclesIso_hom Q C i, Iso.inv_hom_id_assoc,
      HomologicalComplex.toCycles_comp_homologyπ]
  have hπ : Q.map (C.homologyπ i) ≫ hc.desc (CokernelCofork.ofπ _ hzero) =
      mapCycles Q C i ≫ ((Q.mapHomologicalComplex c).obj C).homologyπ i :=
    Cofork.IsColimit.π_desc hc
  have hepi : Epi (Q.map (C.homologyπ i)) := epi_of_isColimit_cofork hc
  refine ⟨hc.desc (CokernelCofork.ofπ _ hzero), ?_, ?_⟩
  · rw [← cancel_epi (((Q.mapHomologicalComplex c).obj C).homologyπ i),
      homologyπ_comp_homologyToMapHomology_assoc, Category.comp_id, hπ,
      ← mapCyclesIso_hom Q C i, Iso.inv_hom_id_assoc]
  · rw [← cancel_epi (Q.map (C.homologyπ i)), Category.comp_id, ← Category.assoc, hπ,
      Category.assoc, mapCycles_comp_homologyπ_comp_homologyToMapHomology]

/-- The morphism `homologyToMapHomology` with its source written as a value of the homology
functor. -/
def homologyFunctorToMapHomology (C : HomologicalComplex B c) (i : ι) :
    (HomologicalComplex.homologyFunctor D c i).obj
        ((Q.mapHomologicalComplex c).obj C) ⟶ Q.obj (C.homology i) :=
  homologyToMapHomology Q C i

/-- The morphism `homologyFunctorToMapHomology` is natural in the complex. -/
@[reassoc]
lemma homologyFunctorToMapHomology_naturality {C C' : HomologicalComplex B c} (ψ : C ⟶ C')
    (i : ι) :
    (HomologicalComplex.homologyFunctor D c i).map
          ((Q.mapHomologicalComplex c).map ψ) ≫
        homologyFunctorToMapHomology Q C' i =
      homologyFunctorToMapHomology Q C i ≫ Q.map (HomologicalComplex.homologyMap ψ i) :=
  homologyToMapHomology_naturality Q ψ i

/-- The composite `Q(Zⁱ(C)) ⟶ Zⁱ(Q(C)) ⟶ Hⁱ(Q(C)) ⟶ Q(Hⁱ(C))` is `Q` of the projection. -/
@[reassoc]
lemma mapCycles_comp_homologyπ_comp_homologyFunctorToMapHomology (C : HomologicalComplex B c)
    (i : ι) :
    mapCycles Q C i ≫ ((Q.mapHomologicalComplex c).obj C).homologyπ i ≫
        homologyFunctorToMapHomology Q C i = Q.map (C.homologyπ i) :=
  mapCycles_comp_homologyπ_comp_homologyToMapHomology Q C i

/-- The cohomology of an injective resolution is zero in positive degrees. -/
theorem isZero_homology_succ {Z : B} (K : InjectiveResolution Z) (n : ℕ) :
    IsZero (K.cocomplex.homology (n + 1)) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact (HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)).2
    (K.exact_succ n)

/-- Let `ψ` be a morphism from an injective resolution to a complex `C`. Then the composite of
`Hⁿ⁺¹(Q(ψ))` and `Hⁿ⁺¹(Q(C)) ⟶ Q(Hⁿ⁺¹(C))` is zero. -/
theorem homologyMap_comp_homologyFunctorToMapHomology_eq_zero {Z : B}
    (K : InjectiveResolution Z) {C : CochainComplex B ℕ} (ψ : K.cocomplex ⟶ C) (n : ℕ) :
    HomologicalComplex.homologyMap
          ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) (n + 1) ≫
        homologyFunctorToMapHomology Q C (n + 1) = 0 := by
  rw [homologyFunctorToMapHomology, homologyToMapHomology_naturality,
    (isZero_homology_succ K n).eq_of_src (HomologicalComplex.homologyMap ψ (n + 1)) 0,
    Q.map_zero, comp_zero]

end Homology

/-- The first edge morphism in terms of the chosen injective resolutions. -/
private theorem edge_app_eq_chosen [HasInjectiveResolutions A] [HasInjectiveResolutions B]
    (P : A ⥤ B) [P.Additive] [P.PreservesInjectiveObjects] (Q : B ⥤ D) [Q.Additive] (n : ℕ)
    (Z : A) :
    (RightDerivedEdge.edge P Q n).app Z =
      ((injectiveResolution (P.obj Z)).isoRightDerivedObj Q n).hom ≫
        HomologicalComplex.homologyMap ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).map
          (RightDerivedEdge.resolutionComparison P Z)) n ≫
        ((injectiveResolution Z).isoRightDerivedObj (P ⋙ Q) n).inv :=
  RightDerivedEdge.edge_app_eq P Q n _ _ _ (RightDerivedEdge.ι_f_zero_comp_resolutionComparison P Z)

section CoEdge

variable [HasInjectiveResolutions A] [HasInjectiveResolutions B]
  (P : A ⥤ B) [P.Additive] [P.PreservesInjectiveObjects]
  (Q : B ⥤ D) [Q.Additive] [PreservesFiniteLimits Q]

/-- The morphism `Rⁿ(P ⋙ Q)(X) ⟶ Q(RⁿP(X))`, given by the chosen injective resolution of `X`. -/
def secondEdgeApp (n : ℕ) (X : A) :
    ((P ⋙ Q).rightDerived n).obj X ⟶ Q.obj ((P.rightDerived n).obj X) :=
  (RightDerivedEdge.isoRightDerivedObjComp P Q (injectiveResolution X) n).hom ≫
    homologyFunctorToMapHomology Q
      ((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj (injectiveResolution X).cocomplex) n ≫
    Q.map ((injectiveResolution X).isoRightDerivedObj P n).inv

omit [HasInjectiveResolutions B] [P.PreservesInjectiveObjects] in
/-- The morphism `secondEdgeApp` in terms of an injective resolution of `X`. -/
@[reassoc]
theorem isoRightDerivedObjComp_inv_comp_secondEdgeApp (n : ℕ) {X : A}
    (I : InjectiveResolution X) :
    (RightDerivedEdge.isoRightDerivedObjComp P Q I n).inv ≫ secondEdgeApp P Q n X =
      homologyFunctorToMapHomology Q
          ((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) n ≫
        Q.map (I.isoRightDerivedObj P n).inv := by
  have hcomm : I.ι.f 0 ≫
      (InjectiveResolution.desc (𝟙 X) (injectiveResolution X) I).f 0 =
        𝟙 X ≫ (injectiveResolution X).ι.f 0 :=
    InjectiveResolution.desc_commutes_zero _ _ _
  have hQ := RightDerivedEdge.isoRightDerivedObjComp_inv_naturality P Q (𝟙 X) I
    (injectiveResolution X) (InjectiveResolution.desc (𝟙 X) (injectiveResolution X) I) hcomm n
  have hP0 := InjectiveResolution.isoRightDerivedObj_inv_naturality (𝟙 X) I
    (injectiveResolution X) (InjectiveResolution.desc (𝟙 X) (injectiveResolution X) I) hcomm P n
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at hQ hP0
  have hP : (I.isoRightDerivedObj P n).inv =
      HomologicalComplex.homologyMap ((P.mapHomologicalComplex (ComplexShape.up ℕ)).map
          (InjectiveResolution.desc (𝟙 X) (injectiveResolution X) I)) n ≫
        ((injectiveResolution X).isoRightDerivedObj P n).inv := hP0
  rw [hQ, secondEdgeApp, Category.assoc, Iso.inv_hom_id_assoc,
    homologyFunctorToMapHomology_naturality_assoc]
  exact congrArg _ (RightDerivedEdge.map_comp_eq_map Q _ _ _ hP.symm)

/-- The natural transformation `Rⁿ(P ⋙ Q) ⟶ RⁿP ⋙ Q`, for `P` that preserves injective objects and
`Q` left exact. It is the edge morphism `Hⁿ ⟶ E₂^{0,n}` of the Grothendieck spectral sequence. -/
def secondEdge (n : ℕ) : (P ⋙ Q).rightDerived n ⟶ P.rightDerived n ⋙ Q where
  app X := secondEdgeApp P Q n X
  naturality X Y g := by
    have hcomm : (injectiveResolution X).ι.f 0 ≫
        (InjectiveResolution.desc g (injectiveResolution Y) (injectiveResolution X)).f 0 =
          g ≫ (injectiveResolution Y).ι.f 0 :=
      InjectiveResolution.desc_commutes_zero _ _ _
    have hQ := RightDerivedEdge.isoRightDerivedObjComp_inv_naturality P Q g
      (injectiveResolution X) (injectiveResolution Y)
      (InjectiveResolution.desc g (injectiveResolution Y) (injectiveResolution X)) hcomm n
    have hP := InjectiveResolution.isoRightDerivedObj_inv_naturality g (injectiveResolution X)
      (injectiveResolution Y)
      (InjectiveResolution.desc g (injectiveResolution Y) (injectiveResolution X)) hcomm P n
    have hP' : ((injectiveResolution X).isoRightDerivedObj P n).inv ≫
        (P.rightDerived n).map g =
          HomologicalComplex.homologyMap ((P.mapHomologicalComplex (ComplexShape.up ℕ)).map
              (InjectiveResolution.desc g (injectiveResolution Y) (injectiveResolution X))) n ≫
            ((injectiveResolution Y).isoRightDerivedObj P n).inv := hP
    rw [← cancel_epi
      (RightDerivedEdge.isoRightDerivedObjComp P Q (injectiveResolution X) n).inv]
    dsimp only [Functor.comp_map]
    rw [← Category.assoc, hQ, Category.assoc,
      isoRightDerivedObjComp_inv_comp_secondEdgeApp P Q n (injectiveResolution Y),
      isoRightDerivedObjComp_inv_comp_secondEdgeApp_assoc P Q n (injectiveResolution X),
      homologyFunctorToMapHomology_naturality_assoc]
    exact congrArg _ (RightDerivedEdge.map_comp_eq_map_comp Q _ _ _ _ hP'.symm)

omit [HasInjectiveResolutions B] [P.PreservesInjectiveObjects] in
/-- The morphism `secondEdge` on the cycles of an injective resolution of `X`. -/
theorem secondEdge_app_eq (n : ℕ) {X : A} (I : InjectiveResolution X) :
    mapCycles Q ((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) n ≫
      ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        ((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)).homologyπ n ≫
        (I.isoRightDerivedObj (P ⋙ Q) n).inv ≫ (secondEdge P Q n).app X =
      Q.map (((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homologyπ n) ≫
        Q.map (I.isoRightDerivedObj P n).inv := by
  have h := mapCycles_comp_homologyπ_comp_homologyFunctorToMapHomology Q
    ((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) n
  change mapCycles Q _ n ≫ _ ≫ (RightDerivedEdge.isoRightDerivedObjComp P Q I n).inv ≫
    secondEdgeApp P Q n X = _
  rw [isoRightDerivedObjComp_inv_comp_secondEdgeApp P Q n I]
  exact comp_comp_comp_eq _ _ _ _ _ h

/-- The composite `Rⁿ⁺¹Q(P(Z)) ⟶ Rⁿ⁺¹(P ⋙ Q)(Z) ⟶ Q(Rⁿ⁺¹P(Z))` is zero. -/
theorem edge_comp_secondEdge (n : ℕ) (Z : A) :
    (RightDerivedEdge.edge P Q (n + 1)).app Z ≫ (secondEdge P Q (n + 1)).app Z = 0 := by
  rw [edge_app_eq_chosen]
  exact comp_eq_zero_of_mid _ _ _ _ _ _
    (isoRightDerivedObjComp_inv_comp_secondEdgeApp P Q (n + 1) (injectiveResolution Z))
    (homologyMap_comp_homologyFunctorToMapHomology_eq_zero Q (injectiveResolution (P.obj Z))
      (RightDerivedEdge.resolutionComparison P Z) n)

end CoEdge

section EdgeMono

variable [HasInjectiveResolutions A] (P : A ⥤ B) [P.Additive] [PreservesFiniteLimits P]
  {X : A} (I : InjectiveResolution X) (J : InjectiveResolution (P.obj X))

omit [HasInjectiveResolutions A] [PreservesFiniteLimits P] in
/-- The augmentation `Z ⟶ K⁰` of an injective resolution `K` of `Z`. -/
def augOf {Z : B} (K : InjectiveResolution Z) : Z ⟶ K.cocomplex.X 0 := K.ι.f 0

omit [HasInjectiveResolutions A] [PreservesFiniteLimits P] in
/-- The composite of the augmentation and the differential is zero. -/
@[reassoc]
theorem augOf_comp_d {Z : B} (K : InjectiveResolution Z) :
    augOf K ≫ K.cocomplex.d 0 1 = 0 :=
  K.ι_f_zero_comp_complex_d

omit [HasInjectiveResolutions A] [PreservesFiniteLimits P] in
/-- The sequence `Z ⟶ K⁰ ⟶ K¹` is exact. -/
theorem exact_augOf {Z : B} (K : InjectiveResolution Z) :
    (ShortComplex.mk (augOf K) (K.cocomplex.d 0 1) (augOf_comp_d K)).Exact :=
  K.exact₀

/-- The morphism `P(X) ⟶ P(I⁰)` for an injective resolution `I` of `X`. -/
def mapAug : P.obj X ⟶ ((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).X 0 :=
  P.map (I.ι.f 0)

omit [HasInjectiveResolutions A] [PreservesFiniteLimits P] in
/-- The composite `P(X) ⟶ P(I⁰) ⟶ P(I¹)` is zero. -/
@[reassoc]
theorem mapAug_comp_d :
    mapAug P I ≫ ((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).d 0 1 = 0 :=
  RightDerivedEdge.map_ι_f_zero_comp_d P I

/-- If `P` is left exact, then `P(X) ⟶ P(I⁰)` is a monomorphism. -/
instance mono_mapAug : Mono (mapAug P I) :=
  mono_of_isLimit_fork (KernelFork.mapIsLimit _ I.isLimitKernelFork P)

omit [HasInjectiveResolutions A] in
/-- If `P` is left exact, then `P(X) ⟶ P(I⁰) ⟶ P(I¹)` is exact. -/
theorem exact_mapAug :
    (ShortComplex.mk (mapAug P I)
        (((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).d 0 1)
        (mapAug_comp_d P I)).Exact :=
  ShortComplex.exact_of_f_is_kernel _ (KernelFork.mapIsLimit _ I.isLimitKernelFork P)

/-- An extension `P(I⁰) ⟶ J⁰` of the augmentation of an injective resolution `J` of `P(X)`. -/
def retractionZero :
    ((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).X 0 ⟶ J.cocomplex.X 0 :=
  Injective.factorThru (augOf J) (mapAug P I)

omit [HasInjectiveResolutions A] in
/-- The morphism `retractionZero` extends the augmentation. -/
@[reassoc]
theorem mapAug_comp_retractionZero : mapAug P I ≫ retractionZero P I J = augOf J :=
  Injective.comp_factorThru _ _

omit [HasInjectiveResolutions A] in
/-- The composite `P(X) ⟶ P(I⁰) ⟶ J⁰ ⟶ J¹` is zero. -/
theorem mapAug_comp_retractionZero_comp_d :
    mapAug P I ≫ retractionZero P I J ≫ J.cocomplex.d 0 1 = 0 := by
  rw [mapAug_comp_retractionZero_assoc, augOf_comp_d]

/-- A morphism `P(I¹) ⟶ J¹` that is compatible with `retractionZero`. -/
def retractionOne :
    ((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).X 1 ⟶ J.cocomplex.X 1 :=
  (exact_mapAug P I).descToInjective (retractionZero P I J ≫ J.cocomplex.d 0 1)
    (mapAug_comp_retractionZero_comp_d P I J)

omit [HasInjectiveResolutions A] in
/-- The morphisms `retractionZero` and `retractionOne` commute with the differentials. -/
@[reassoc]
theorem d_comp_retractionOne :
    ((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).d 0 1 ≫
        retractionOne P I J = retractionZero P I J ≫ J.cocomplex.d 0 1 :=
  (exact_mapAug P I).comp_descToInjective _ _

variable (φ : J.cocomplex ⟶ (P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)
  (hφ : augOf J ≫ φ.f 0 = mapAug P I)

omit [HasInjectiveResolutions A] in
include hφ in
/-- The morphisms `retractionZero ≫ φ⁰` and `𝟙` agree on the augmentation. -/
theorem mapAug_comp_retractionZero_comp_comparison_sub :
    mapAug P I ≫ (retractionZero P I J ≫ φ.f 0 - 𝟙 _) = 0 := by
  rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
    mapAug_comp_retractionZero, hφ, sub_self]

omit [HasInjectiveResolutions A] in
include hφ in
/-- The morphisms `φ⁰ ≫ retractionZero` and `𝟙` agree on the augmentation. -/
theorem augOf_comp_comparison_comp_retractionZero_sub :
    augOf J ≫ (φ.f 0 ≫ retractionZero P I J - 𝟙 _) = 0 := by
  rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hφ,
    mapAug_comp_retractionZero, sub_self]

/-- A morphism `J¹ ⟶ J⁰` that is a homotopy from `φ ≫ retraction` to the identity in degree zero. -/
def homotopyZero : J.cocomplex.X 1 ⟶ J.cocomplex.X 0 :=
  (exact_augOf J).descToInjective (φ.f 0 ≫ retractionZero P I J - 𝟙 _)
    (augOf_comp_comparison_comp_retractionZero_sub P I J φ hφ)

omit [HasInjectiveResolutions A] in
/-- The definition of `homotopyZero`. -/
@[reassoc]
theorem d_comp_homotopyZero :
    J.cocomplex.d 0 1 ≫ homotopyZero P I J φ hφ = φ.f 0 ≫ retractionZero P I J - 𝟙 _ :=
  (exact_augOf J).comp_descToInjective _ _

omit [HasInjectiveResolutions A] in
/-- The morphism `φ¹ ≫ retractionOne - 𝟙 - homotopyZero ≫ d` is zero on the boundaries. -/
theorem d_comp_comparison_comp_retractionOne_sub :
    J.cocomplex.d 0 1 ≫ (φ.f 1 ≫ retractionOne P I J - 𝟙 _ -
        homotopyZero P I J φ hφ ≫ J.cocomplex.d 0 1) = 0 := by
  simp only [Preadditive.comp_sub, Category.comp_id, Category.assoc,
    ← HomologicalComplex.Hom.comm_assoc, d_comp_retractionOne, d_comp_homotopyZero_assoc,
    Preadditive.sub_comp, Category.id_comp]
  abel

/-- A morphism `J² ⟶ J¹` that is a homotopy from `φ ≫ retraction` to the identity in degree one. -/
def homotopyOne : J.cocomplex.X 2 ⟶ J.cocomplex.X 1 :=
  (J.exact_succ 0).descToInjective
    (φ.f 1 ≫ retractionOne P I J - 𝟙 _ - homotopyZero P I J φ hφ ≫ J.cocomplex.d 0 1)
    (d_comp_comparison_comp_retractionOne_sub P I J φ hφ)

omit [HasInjectiveResolutions A] in
/-- The definition of `homotopyOne`. -/
@[reassoc]
theorem d_comp_homotopyOne :
    J.cocomplex.d 1 2 ≫ homotopyOne P I J φ hφ =
      φ.f 1 ≫ retractionOne P I J - 𝟙 _ -
        homotopyZero P I J φ hφ ≫ J.cocomplex.d 0 1 :=
  (J.exact_succ 0).comp_descToInjective _ _

omit [HasInjectiveResolutions A] in
/-- The morphism `φ¹ ≫ retractionOne` is the identity up to the homotopy. -/
theorem comparison_comp_retractionOne :
    φ.f 1 ≫ retractionOne P I J =
      𝟙 _ + J.cocomplex.d 1 2 ≫ homotopyOne P I J φ hφ +
        homotopyZero P I J φ hφ ≫ J.cocomplex.d 0 1 := by
  rw [d_comp_homotopyOne]
  abel

omit [HasInjectiveResolutions A] in
include hφ in
/-- Let `P` be left exact, let `I` and `J` be injective resolutions of `X` and `P(X)`, and let
`φ : J ⟶ P(I)` be compatible with the augmentations. Then `H¹(Q(φ))` is a monomorphism. -/
theorem mono_homologyMap_map_one (Q : B ⥤ D) [Q.Additive] :
    Mono (HomologicalComplex.homologyMap
      ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) 1) := by
  rw [HomologicalComplex.mono_homologyMap_iff_up_to_refinements _ 0 1 2 (by simp) (by simp)]
  intro T x₂ hx₂ y₁ hy₁
  refine ⟨T, 𝟙 T, inferInstance,
    y₁ ≫ Q.map (retractionZero P I J) - x₂ ≫ Q.map (homotopyZero P I J φ hφ), ?_⟩
  have hx : x₂ ≫ Q.map (J.cocomplex.d 1 2) = 0 := hx₂
  have hy : x₂ ≫ Q.map (φ.f 1) =
      y₁ ≫ Q.map (((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).d 0 1) := hy₁
  have hd : ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex).d 0 1 =
      Q.map (J.cocomplex.d 0 1) := rfl
  rw [Category.id_comp, hd, Preadditive.sub_comp, Category.assoc, Category.assoc,
    ← Q.map_comp (retractionZero P I J) (J.cocomplex.d 0 1),
    ← Q.map_comp (homotopyZero P I J φ hφ) (J.cocomplex.d 0 1),
    ← d_comp_retractionOne P I J,
    Q.map_comp (((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).d 0 1)
      (retractionOne P I J),
    ← Category.assoc y₁, ← hy, Category.assoc,
    ← Q.map_comp (φ.f 1) (retractionOne P I J), comparison_comp_retractionOne P I J φ hφ,
    Q.map_add, Q.map_add, Q.map_id, Preadditive.comp_add, Preadditive.comp_add]
  have hvanish : x₂ ≫ Q.map (J.cocomplex.d 1 2 ≫ homotopyOne P I J φ hφ) = 0 := by
    rw [Q.map_comp, ← Category.assoc, hx, zero_comp]
  have hid : x₂ ≫ 𝟙 (Q.obj (J.cocomplex.X 1)) = x₂ := Category.comp_id x₂
  rw [hvanish, hid]
  abel

/-- If `P` is left exact, then `R¹Q(P(Z)) ⟶ R¹(P ⋙ Q)(Z)` is a monomorphism. -/
theorem mono_edge_app_one [HasInjectiveResolutions B] [P.PreservesInjectiveObjects]
    (Q : B ⥤ D) [Q.Additive] (Z : A) :
    Mono ((RightDerivedEdge.edge P Q 1).app Z) := by
  rw [edge_app_eq_chosen]
  have h : Mono ((injectiveResolution Z).isoRightDerivedObj (P ⋙ Q) 1).inv := inferInstance
  exact mono_comp' inferInstance (mono_comp' (mono_homologyMap_map_one P (injectiveResolution Z)
    (injectiveResolution (P.obj Z)) (RightDerivedEdge.resolutionComparison P Z)
    (RightDerivedEdge.ι_f_zero_comp_resolutionComparison P Z) Q) h)

end EdgeMono

end DCAG.Cohomology.RightDerivedCoEdge

end
