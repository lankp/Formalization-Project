/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/UnionPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Equivalence
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.QuadruplePullback
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Union

/-!
# The pullback of classes of quadruples

Let `𝒜` be a graded algebra on a scheme `S` and `T` a scheme over `S`.  The pullback of
quadruples along `g : T' ⟶ T` respects strict equivalence and equivalence.  Hence it gives maps
`F_d(T) → F_d(T')` and `F(T) → F(T')`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.homOfMulSheaf`: a homomorphism of graded algebras
  from a multiplicative family of morphisms.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.laurentPullbackIso`: the pullback of an isomorphism
  of Laurent algebras.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.pullback` and
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.F.pullback`: the maps on classes.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.StrictlyEquivalent.pullback`,
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.CompatibleAt.pullback` and
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.Equivalent.pullback`: the pullback
  respects the three relations.

## References

* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01NX](https://stacks.math.columbia.edu/tag/01NX)
* [Stacks Project, Tag 01NW](https://stacks.math.columbia.edu/tag/01NW)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace

open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.SheafOfModules.TensorPower

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

universe v₁ v₂ u₁ u₂ u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

section Abstract

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E] (G : D ⥤ E)

/-- Let `G` be a functor between monoidal categories with comparisons `G(X ⊗ Y) ⟶ G X ⊗ G Y`.  If
morphisms `u`, `u'` and `w` are compatible with two multiplications, then so are their images under
`G`, conjugated by morphisms compatible with the multiplications and the comparisons. -/
private theorem mul_transport_of_comparison {Ap Ap' App Bq Bq' Bqq : D}
    {A'p A'p' A'pp B'q B'q' B'qq : E}
    (cp : G.obj Ap ⟶ A'p) [IsIso cp] (cp' : G.obj Ap' ⟶ A'p') [IsIso cp']
    (cpp : G.obj App ⟶ A'pp) [IsIso cpp]
    (dq : G.obj Bq ⟶ B'q) (dq' : G.obj Bq' ⟶ B'q') (dqq : G.obj Bqq ⟶ B'qq)
    (tA : G.obj (Ap ⊗ Ap') ⟶ G.obj Ap ⊗ G.obj Ap') [IsIso tA]
    (tB : G.obj (Bq ⊗ Bq') ⟶ G.obj Bq ⊗ G.obj Bq')
    (m : Ap ⊗ Ap' ⟶ App) (m' : A'p ⊗ A'p' ⟶ A'pp)
    (n : Bq ⊗ Bq' ⟶ Bqq) (n' : B'q ⊗ B'q' ⟶ B'qq)
    (u : Ap ⟶ Bq) (u' : Ap' ⟶ Bq') (w : App ⟶ Bqq)
    (hm : tA ≫ (cp ⊗ₘ cp') ≫ m' = G.map m ≫ cpp)
    (hn : tB ≫ (dq ⊗ₘ dq') ≫ n' = G.map n ≫ dqq)
    (hnat : G.map (u ⊗ₘ u') ≫ tB = tA ≫ (G.map u ⊗ₘ G.map u'))
    (h : m ≫ w = (u ⊗ₘ u') ≫ n) :
    m' ≫ inv cpp ≫ G.map w ≫ dqq =
      ((inv cp ≫ G.map u ≫ dq) ⊗ₘ (inv cp' ≫ G.map u' ≫ dq')) ≫ n' := by
  have hcu : (cp ⊗ₘ cp') ≫
        ((inv cp ≫ G.map u ≫ dq) ⊗ₘ (inv cp' ≫ G.map u' ≫ dq')) =
      (G.map u ⊗ₘ G.map u') ≫ (dq ⊗ₘ dq') := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom]
    simp only [IsIso.hom_inv_id_assoc]
    rw [← MonoidalCategory.tensorHom_comp_tensorHom]
  have hmw : G.map m ≫ G.map w = G.map (u ⊗ₘ u') ≫ G.map n :=
    (G.map_comp m w).symm.trans ((congrArg G.map h).trans (G.map_comp (u ⊗ₘ u') n))
  have hLHS : tA ≫ (cp ⊗ₘ cp') ≫ m' ≫ inv cpp ≫ G.map w ≫ dqq =
      G.map (u ⊗ₘ u') ≫ G.map n ≫ dqq := by
    rw [← Category.assoc (cp ⊗ₘ cp'), ← Category.assoc tA, hm, Category.assoc,
      IsIso.hom_inv_id_assoc, ← Category.assoc, hmw, Category.assoc]
  have hRHS : tA ≫ (cp ⊗ₘ cp') ≫
        ((inv cp ≫ G.map u ≫ dq) ⊗ₘ (inv cp' ≫ G.map u' ≫ dq')) ≫ n' =
      G.map (u ⊗ₘ u') ≫ G.map n ≫ dqq := by
    rw [← Category.assoc (cp ⊗ₘ cp'), hcu, Category.assoc, ← Category.assoc tA, ← hnat,
      Category.assoc, hn]
  refine (cancel_epi (tA ≫ (cp ⊗ₘ cp'))).mp ?_
  simp only [Category.assoc]
  exact hLHS.trans hRHS.symm

end Abstract

variable {T' T S : Scheme.{u}}

section GradedAlgebraHom

variable {Z : RingedSpace.{u, u}}
  (A B : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Z))

/-- A homomorphism of graded algebras is compatible with the multiplications as morphisms from the
tensor product. -/
theorem mulSheaf_comp_app (φ : A ⟶ B) (i j : ℤ) :
    A.mulSheaf i j ≫ φ.app (i + j) = (φ.app i ⊗ₘ φ.app j) ≫ B.mulSheaf i j :=
  tensor_hom_ext fun U x y ↦
    (congrArg ((φ.app (i + j)).val.app U)
        (SheafOfModules.GradedAlgebra.mulSheaf_unit A i j U x y)).trans
      ((φ.map_mul i j U x y).trans
        ((SheafOfModules.GradedAlgebra.mulSheaf_unit B i j U
              ((φ.app i).val.app U x) ((φ.app j).val.app U y)).symm.trans
          (congrArg ((B.mulSheaf i j).val.app U)
            (tensorHom_tmul (φ.app i) (φ.app j) U x y).symm)))

/-- A family of morphisms compatible with the multiplications as morphisms from the tensor product
preserves products of sections. -/
theorem map_mul_of_mulSheaf_comp (φ : ∀ n : ℤ, A.piece n ⟶ B.piece n)
    (h : ∀ i j : ℤ, A.mulSheaf i j ≫ φ (i + j) = (φ i ⊗ₘ φ j) ≫ B.mulSheaf i j)
    (i j : ℤ) (U : (Opens Z.carrier)ᵒᵖ)
    (x : (A.piece i).val.obj U) (y : (A.piece j).val.obj U) :
    (φ (i + j)).val.app U ((A.mul i j).app U x y) =
      (B.mul i j).app U ((φ i).val.app U x) ((φ j).val.app U y) :=
  (((congrArg ((φ (i + j)).val.app U)
            (SheafOfModules.GradedAlgebra.mulSheaf_unit A i j U x y)).symm.trans
        (congrArg (fun ψ ↦ ψ.val.app U (tmul Z (A.piece i) (A.piece j) U x y)) (h i j))).trans
      (congrArg ((B.mulSheaf i j).val.app U)
        (tensorHom_tmul (φ i) (φ j) U x y))).trans
    (SheafOfModules.GradedAlgebra.mulSheaf_unit B i j U
      ((φ i).val.app U x) ((φ j).val.app U y))

/-- The homomorphism of graded algebras given by a family of morphisms compatible with the
multiplications. -/
def homOfMulSheaf (φ : ∀ n : ℤ, A.piece n ⟶ B.piece n)
    (h : ∀ i j : ℤ, A.mulSheaf i j ≫ φ (i + j) = (φ i ⊗ₘ φ j) ≫ B.mulSheaf i j) : A ⟶ B :=
  { app := φ
    map_mul := map_mul_of_mulSheaf_comp A B φ h }

/-- The components of `homOfMulSheaf A B φ h`. -/
@[simp] theorem homOfMulSheaf_app (φ : ∀ n : ℤ, A.piece n ⟶ B.piece n)
    (h : ∀ i j : ℤ, A.mulSheaf i j ≫ φ (i + j) = (φ i ⊗ₘ φ j) ≫ B.mulSheaf i j) (n : ℤ) :
    (homOfMulSheaf A B φ h).app n = φ n := rfl

end GradedAlgebraHom

section Transport

variable (g : T' ⟶ T) (L L' : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L']

/-- The pullback along `g` of a morphism `L^{⊗ p} ⟶ (L')^{⊗ q}`, as a morphism
`(g^*L)^{⊗ p} ⟶ (g^*L')^{⊗ q}`. -/
def laurentTransport (p q : ℤ) (u : (laurent L).piece p ⟶ (laurent L').piece q) :
    (laurent ((pullbackFunctor (ringedSpaceHom g)).obj L)).piece p ⟶
      (laurent ((pullbackFunctor (ringedSpaceHom g)).obj L')).piece q :=
  inv (laurentPullback g L p) ≫
    (pullbackFunctor (ringedSpaceHom g)).map u ≫ laurentPullback g L' q

/-- The pullback along `g` of an isomorphism `L^{⊗ p} ≅ (L')^{⊗ q}`, as an isomorphism
`(g^*L)^{⊗ p} ≅ (g^*L')^{⊗ q}`. -/
def laurentTransportIso (p q : ℤ) (e : (laurent L).piece p ≅ (laurent L').piece q) :
    (laurent ((pullbackFunctor (ringedSpaceHom g)).obj L)).piece p ≅
      (laurent ((pullbackFunctor (ringedSpaceHom g)).obj L')).piece q :=
  (asIso (laurentPullback g L p)).symm ≪≫
    (pullbackFunctor (ringedSpaceHom g)).mapIso e ≪≫ asIso (laurentPullback g L' q)

/-- The morphism of `laurentTransportIso g L L' p q e` is `laurentTransport` of that of `e`. -/
@[simp] theorem laurentTransportIso_hom (p q : ℤ)
    (e : (laurent L).piece p ≅ (laurent L').piece q) :
    (laurentTransportIso g L L' p q e).hom = laurentTransport g L L' p q e.hom := rfl

/-- The pullback `laurentTransport` of a composite is the composite of the pullbacks. -/
theorem laurentTransport_comp
    (L'' : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L'']
    (p q r : ℤ) (u : (laurent L).piece p ⟶ (laurent L').piece q)
    (v : (laurent L').piece q ⟶ (laurent L'').piece r) :
    laurentTransport g L L'' p r (u ≫ v) =
      laurentTransport g L L' p q u ≫ laurentTransport g L' L'' q r v := by
  simp only [laurentTransport, CategoryTheory.Functor.map_comp, Category.assoc,
    IsIso.hom_inv_id_assoc]

/-- The pullback `laurentTransport` of an identity is the identity. -/
theorem laurentTransport_id (p : ℤ) :
    laurentTransport g L L p p (CategoryStruct.id ((laurent L).piece p)) =
      CategoryStruct.id ((laurent ((pullbackFunctor (ringedSpaceHom g)).obj L)).piece p) := by
  simp only [laurentTransport, CategoryTheory.Functor.map_id, Category.id_comp, IsIso.inv_hom_id]

/-- If `u`, `u'` and `w` are compatible with the multiplications of the Laurent algebras, so are
their pullbacks. -/
theorem laurentTransport_mulSheaf (p q p' q' : ℤ)
    (u : (laurent L).piece p ⟶ (laurent L').piece q)
    (u' : (laurent L).piece p' ⟶ (laurent L').piece q')
    (w : (laurent L).piece (p + p') ⟶ (laurent L').piece (q + q'))
    (h : (laurent L).mulSheaf p p' ≫ w = (u ⊗ₘ u') ≫ (laurent L').mulSheaf q q') :
    (laurent ((pullbackFunctor (ringedSpaceHom g)).obj L)).mulSheaf p p' ≫
        laurentTransport g L L' (p + p') (q + q') w =
      (laurentTransport g L L' p q u ⊗ₘ laurentTransport g L L' p' q' u') ≫
        (laurent ((pullbackFunctor (ringedSpaceHom g)).obj L')).mulSheaf q q' := by
  rw [laurent_mulSheaf_eq, laurent_mulSheaf_eq] at h
  rw [laurent_mulSheaf_eq, laurent_mulSheaf_eq]
  exact mul_transport_of_comparison (pullbackFunctor (ringedSpaceHom g))
    (laurentPullback g L p) (laurentPullback g L p') (laurentPullback g L (p + p'))
    (laurentPullback g L' q) (laurentPullback g L' q') (laurentPullback g L' (q + q'))
    (pullbackTensorComparison (ringedSpaceHom g) ((laurent L).piece p) ((laurent L).piece p'))
    (pullbackTensorComparison (ringedSpaceHom g) ((laurent L').piece q) ((laurent L').piece q'))
    (laurentMul L p p') (laurentMul ((pullbackFunctor (ringedSpaceHom g)).obj L) p p')
    (laurentMul L' q q') (laurentMul ((pullbackFunctor (ringedSpaceHom g)).obj L') q q')
    u u' w (laurentPullback_mul g L p p') (laurentPullback_mul g L' q q')
    (pullbackTensorComparison_naturality_tensorHom (ringedSpaceHom g) u u') h

/-- If `u : L^{⊗ 0} ⟶ (L')^{⊗ 0}` preserves the unit, so does its pullback. -/
theorem laurentTransport_oneHom (u : (laurent L).piece 0 ⟶ (laurent L').piece 0)
    (h : SheafOfModules.GradedAlgebra.oneHom (laurent L) ≫ u =
      SheafOfModules.GradedAlgebra.oneHom (laurent L')) :
    SheafOfModules.GradedAlgebra.oneHom
          (laurent ((pullbackFunctor (ringedSpaceHom g)).obj L)) ≫
        laurentTransport g L L' 0 0 u =
      SheafOfModules.GradedAlgebra.oneHom
        (laurent ((pullbackFunctor (ringedSpaceHom g)).obj L')) := by
  have hu : u = CategoryStruct.id
      (𝟙_ (SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))) :=
    (Category.id_comp u).symm.trans
      (((congrArg (fun z ↦ z ≫ u) (oneHom_laurent L)).symm.trans h).trans (oneHom_laurent L'))
  have hmapu : (pullbackFunctor (ringedSpaceHom g)).map u =
      CategoryStruct.id ((pullbackFunctor (ringedSpaceHom g)).obj
        (𝟙_ (SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)))) :=
    (congrArg (fun z ↦ (pullbackFunctor (ringedSpaceHom g)).map z) hu).trans
      (CategoryTheory.Functor.map_id (pullbackFunctor (ringedSpaceHom g)) _)
  have hmid : (pullbackFunctor (ringedSpaceHom g)).map u ≫ laurentPullback g L' 0 =
      laurentPullback g L 0 :=
    (congrArg (fun z ↦ z ≫ laurentPullback g L' 0) hmapu).trans
      ((Category.id_comp (laurentPullback g L' 0)).trans
        ((laurentPullback_zero g L').trans (laurentPullback_zero g L).symm))
  have hT : laurentTransport g L L' 0 0 u =
      CategoryStruct.id
        ((laurent ((pullbackFunctor (ringedSpaceHom g)).obj L)).piece 0) :=
    (congrArg (fun z ↦ inv (laurentPullback g L 0) ≫ z) hmid).trans
      (IsIso.inv_hom_id (laurentPullback g L 0))
  refine Eq.trans (congrArg (fun z ↦ SheafOfModules.GradedAlgebra.oneHom
    (laurent ((pullbackFunctor (ringedSpaceHom g)).obj L)) ≫ z) hT) ?_
  refine Eq.trans (Category.comp_id _) ?_
  exact (oneHom_laurent ((pullbackFunctor (ringedSpaceHom g)).obj L)).trans
    (oneHom_laurent ((pullbackFunctor (ringedSpaceHom g)).obj L')).symm

end Transport

section Functorial

variable (g : T' ⟶ T) {L L' : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L']

/-- The pullback of a homomorphism of Laurent algebras. -/
def laurentPullbackHom (φ : laurent L ⟶ laurent L') :
    laurent ((pullbackFunctor (ringedSpaceHom g)).obj L) ⟶
      laurent ((pullbackFunctor (ringedSpaceHom g)).obj L') :=
  homOfMulSheaf _ _ (fun n ↦ laurentTransport g L L' n n (φ.app n))
    fun i j ↦ laurentTransport_mulSheaf g L L' i i j j (φ.app i) (φ.app j) (φ.app (i + j))
      (mulSheaf_comp_app (laurent L) (laurent L') φ i j)

/-- The components of `laurentPullbackHom g φ`. -/
@[simp] theorem laurentPullbackHom_app (φ : laurent L ⟶ laurent L') (n : ℤ) :
    (laurentPullbackHom g φ).app n = laurentTransport g L L' n n (φ.app n) := rfl

/-- The pullback of the identity of a Laurent algebra is the identity. -/
theorem laurentPullbackHom_id :
    laurentPullbackHom g (CategoryStruct.id (laurent L)) =
      CategoryStruct.id (laurent ((pullbackFunctor (ringedSpaceHom g)).obj L)) :=
  SheafOfModules.GradedAlgebra.Hom.ext fun n ↦ laurentTransport_id g L n

/-- The pullback of a composite of homomorphisms of Laurent algebras is the composite of the
pullbacks. -/
theorem laurentPullbackHom_comp
    {L'' : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L'']
    (φ : laurent L ⟶ laurent L') (φ' : laurent L' ⟶ laurent L'') :
    laurentPullbackHom g (φ ≫ φ') = laurentPullbackHom g φ ≫ laurentPullbackHom g φ' :=
  SheafOfModules.GradedAlgebra.Hom.ext fun n ↦
    laurentTransport_comp g L L' L'' n n n (φ.app n) (φ'.app n)

/-- The pullback of an isomorphism of Laurent algebras. -/
def laurentPullbackIso (γ : laurent L ≅ laurent L') :
    laurent ((pullbackFunctor (ringedSpaceHom g)).obj L) ≅
      laurent ((pullbackFunctor (ringedSpaceHom g)).obj L') where
  hom := laurentPullbackHom g γ.hom
  inv := laurentPullbackHom g γ.inv
  hom_inv_id := (laurentPullbackHom_comp g γ.hom γ.inv).symm.trans
    ((congrArg (laurentPullbackHom g) γ.hom_inv_id).trans (laurentPullbackHom_id g))
  inv_hom_id := (laurentPullbackHom_comp g γ.inv γ.hom).symm.trans
    ((congrArg (laurentPullbackHom g) γ.inv_hom_id).trans (laurentPullbackHom_id g))

/-- The components of `laurentPullbackIso g γ`. -/
@[simp] theorem laurentPullbackIso_hom_app (γ : laurent L ≅ laurent L') (n : ℤ) :
    (laurentPullbackIso g γ).hom.app n = laurentTransport g L L' n n (γ.hom.app n) := rfl

end Functorial

namespace Twisting

variable {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d d' : ℤ}
  {L L' : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L']

/-- If `u : L^{⊗ p} ⟶ (L')^{⊗ q}` carries `ψ` to `ψ'`, up to a morphism `φ` of the pieces of `𝒜`,
then its pullback carries `g^*ψ` to `g^*ψ'`, up to the pullback of `φ`. -/
theorem pullbackApp_comp_laurentTransport (ψ : Twisting f A d L) (ψ' : Twisting f A d' L')
    (g : T' ⟶ T) (p q : ℤ) (u : (laurent L).piece p ⟶ (laurent L').piece q)
    (φ : A.piece (p * d) ⟶ A.piece (q * d'))
    (h : ψ.app p ≫ u = (pullbackFunctor (ringedSpaceHom f)).map φ ≫ ψ'.app q) :
    ψ.pullbackApp g p ≫ laurentTransport g L L' p q u =
      (pullbackFunctor (ringedSpaceHom (g ≫ f))).map φ ≫ ψ'.pullbackApp g q := by
  simp only [pullbackApp, laurentTransport, Category.assoc, IsIso.hom_inv_id_assoc]
  slice_lhs 2 3 => rw [← CategoryTheory.Functor.map_comp]
  rw [h, CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  slice_lhs 1 2 => rw [compComparison_naturality g f φ]
  simp only [Category.assoc]

/-- If `u : L^{⊗ n} ⟶ (L')^{⊗ n}` carries `ψ` to `ψ'`, then its pullback carries `g^*ψ` to `g^*ψ'`.
-/
theorem pullbackApp_comp_laurentTransport_of_app (ψ : Twisting f A d L) (ψ' : Twisting f A d L')
    (g : T' ⟶ T) (n : ℤ) (u : (laurent L).piece n ⟶ (laurent L').piece n)
    (h : ψ.app n ≫ u = ψ'.app n) :
    ψ.pullbackApp g n ≫ laurentTransport g L L' n n u = ψ'.pullbackApp g n := by
  refine Eq.trans (pullbackApp_comp_laurentTransport ψ ψ' g n n u
    (CategoryStruct.id (A.piece (n * d)))
    (h.trans ((Category.id_comp (ψ'.app n)).symm.trans
      (congrArg (fun z ↦ z ≫ ψ'.app n)
        (CategoryTheory.Functor.map_id (pullbackFunctor (ringedSpaceHom f))
          (A.piece (n * d))).symm)))) ?_
  exact (congrArg (fun z ↦ z ≫ ψ'.pullbackApp g n)
      (CategoryTheory.Functor.map_id (pullbackFunctor (ringedSpaceHom (g ≫ f)))
        (A.piece (n * d)))).trans (Category.id_comp _)

end Twisting

namespace Quadruple

variable {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d d' : ℤ}

/-- The pullbacks of strictly equivalent quadruples are strictly equivalent. -/
@[stacks 01NS "strict equivalence and pullback"]
theorem StrictlyEquivalent.pullback {P Q : Quadruple f A d} (h : StrictlyEquivalent P Q)
    (g : T' ⟶ T) : StrictlyEquivalent (P.pullback g) (Q.pullback g) := by
  obtain ⟨γ, hψ⟩ := (strictlyEquivalent_iff_exists_hom P Q).mp h
  refine (strictlyEquivalent_iff_exists_hom _ _).mpr ⟨laurentPullbackIso g γ, fun n ↦ ?_⟩
  exact Twisting.pullbackApp_comp_laurentTransport_of_app P.twisting Q.twisting g n
    (γ.hom.app n) (hψ n)

/-- The pullbacks of two quadruples compatible at `(a, a')` are compatible at `(a, a')`. -/
theorem CompatibleAt.pullback {P : Quadruple f A d} {Q : Quadruple f A d'} {a a' : ℤ}
    (h : CompatibleAt P Q a a') (g : T' ⟶ T) :
    CompatibleAt (P.pullback g) (Q.pullback g) a a' := by
  obtain ⟨hm, γ, hmul, hone, hψ⟩ := h
  refine ⟨hm, fun p q hpq ↦ laurentTransportIso g P.L Q.L p q (γ p q hpq), ?_, ?_, ?_⟩
  · intro p q p' q' hpq hpq'
    exact (laurentTransport_mulSheaf g P.L Q.L p q p' q' (γ p q hpq).hom (γ p' q' hpq').hom
      (γ (p + p') (q + q') (hpq.add hpq')).hom (hmul p q p' q' hpq hpq').symm).symm
  · exact laurentTransport_oneHom g P.L Q.L (γ 0 0 (IsScaledPair.zero a a')).hom hone
  · intro p q hpq
    exact Twisting.pullbackApp_comp_laurentTransport P.twisting Q.twisting g p q
      (γ p q hpq).hom (eqToHom (congrArg A.piece (hpq.degree_eq hm))) (hψ p q hpq)

/-- The pullbacks of equivalent quadruples are equivalent. -/
@[stacks 01NS "equivalence and pullback"]
theorem Equivalent.pullback {P : Quadruple f A d} {Q : Quadruple f A d'} (h : Equivalent P Q)
    (g : T' ⟶ T) : Equivalent (P.pullback g) (Q.pullback g) :=
  CompatibleAt.pullback h g

end Quadruple

/-- The map `F_d(T) → F_d(T')` of a morphism `g : T' ⟶ T`, given by the pullback of quadruples. -/
@[stacks 01NS "functoriality of `F_d`"]
def Fd.pullback {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)}
    {d : ℤ} (g : T' ⟶ T) (ξ : Fd A d T) : Fd A d T' :=
  ⟨g ≫ ξ.1,
    Quotient.map (sa := Quadruple.setoid ξ.1 A d) (sb := Quadruple.setoid (g ≫ ξ.1) A d)
      (fun P ↦ P.pullback g) (fun _ _ h ↦ Quadruple.StrictlyEquivalent.pullback h g) ξ.2⟩

/-- The map `Fd.pullback g` sends the class of `P` to that of its pullback. -/
@[simp] theorem Fd.pullback_mk
    {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
    (g : T' ⟶ T) (f : T ⟶ S) (P : Quadruple f A d) :
    Fd.pullback g (Fd.mk f P) = Fd.mk (g ≫ f) (P.pullback g) := rfl

/-- The structure morphism of the pullback of a class in `F_d(T)` is the composite. -/
@[simp] theorem Fd.pullback_fst
    {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
    (g : T' ⟶ T) (ξ : Fd A d T) : (Fd.pullback g ξ).1 = g ≫ ξ.1 := rfl

/-- The map `F(T) → F(T')` of a morphism `g : T' ⟶ T`, given by the pullback of quadruples. -/
def F.pullback {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)}
    (g : T' ⟶ T) (ξ : F A T) : F A T' :=
  ⟨g ≫ ξ.1,
    Quot.lift
      (fun P : PositiveQuadruple ξ.1 A ↦
        Quot.mk (UnionRel (f := g ≫ ξ.1) (A := A)) ⟨P.1, P.2.pullback g⟩)
      (fun _ _ hrel ↦ by
        cases hrel with
        | strict hs => exact Quot.sound (UnionRel.strict (hs.pullback g))
        | equivalent he => exact Quot.sound (UnionRel.equivalent (he.pullback g)))
      ξ.2⟩

/-- The map `F.pullback g` sends the class of `P` to that of its pullback. -/
@[simp] theorem F.pullback_mk
    {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)}
    (g : T' ⟶ T) (f : T ⟶ S) {d : ℤ} (hd : 0 < d) (P : Quadruple f A d) :
    F.pullback g (F.mk f hd P) = F.mk (g ≫ f) hd (P.pullback g) := rfl

/-- The structure morphism of the pullback of a class in `F(T)` is the composite. -/
@[simp] theorem F.pullback_fst
    {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)}
    (g : T' ⟶ T) (ξ : F A T) : (F.pullback g ξ).1 = g ≫ ξ.1 := rfl

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf
