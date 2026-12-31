/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleLocalRingFibreProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Perfect.RelativeTorAmplitudeBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartOpenNeighborhood
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import SchemeTheory.MoreOnMorphisms.Characterization
public import SchemeTheory.ProEtaleCohomology.ProEtale.Site.GeometricPointStalk
public import SchemeTheory.TopologiesOnSchemes.Etale.Existence

/-!
# The étale local ring of a fibre product

Let `X' = X ×_Y Y'` be a fibre product of algebraic spaces and `x'` a geometric point of `X'`. The
étale local ring of `X'` at `x'` is weakly étale, hence flat, over the tensor product of those of
`X` and `Y'` over that of `Y` at the images of `x'`.

By étale charts the statement reduces to schemes. There the étale local rings are strict
henselizations, and `Spec 𝒪^sh ⟶ X` is weakly étale because a strict henselization is a filtered
colimit of étale algebras.

## References

* [Stacks Project, Tag 0DKD](https://stacks.math.columbia.edu/tag/0DKD)
* [Stacks Project, Tag 05VW](https://stacks.math.columbia.edu/tag/05VW)
* [Stacks Project, Tag 04NG](https://stacks.math.columbia.edu/tag/04NG)
* [Stacks Project, Tag 04KF](https://stacks.math.columbia.edu/tag/04KF)
* [Stacks Project, Tag 03PS](https://stacks.math.columbia.edu/tag/03PS)
* [Stacks Project, Tag 0993](https://stacks.math.columbia.edu/tag/0993)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits IsLocalRing
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Space

/-! ### Tensor products and isomorphisms -/

/-- Isomorphisms `R₁ ≃ R₂`, `A₁ ≃ A₂` and `C₁ ≃ C₂` of commutative rings that are compatible with
the algebra structures give an isomorphism `A₁ ⊗[R₁] C₁ ≃ A₂ ⊗[R₂] C₂`. -/
def tensorRingCongr {R₁ R₂ A₁ A₂ C₁ C₂ : Type*}
    [CommRing R₁] [CommRing R₂] [CommRing A₁] [CommRing A₂] [CommRing C₁] [CommRing C₂]
    [Algebra R₁ A₁] [Algebra R₁ C₁] [Algebra R₂ A₂] [Algebra R₂ C₂]
    (eR : R₁ ≃+* R₂) (eA : A₁ ≃+* A₂) (eC : C₁ ≃+* C₂)
    (hA : ∀ r, eA (algebraMap R₁ A₁ r) = algebraMap R₂ A₂ (eR r))
    (hC : ∀ r, eC (algebraMap R₁ C₁ r) = algebraMap R₂ C₂ (eR r)) :
    A₁ ⊗[R₁] C₁ ≃+* A₂ ⊗[R₂] C₂ := by
  have := RingHomInvPair.of_ringEquiv eR
  have := RingHomInvPair.of_ringEquiv_symm eR
  let fA : A₁ ≃ₛₗ[RingHomClass.toRingHom eR] A₂ :=
    { __ := eA.toAddEquiv
      map_smul' := fun r a ↦ by
        change eA (r • a) = eR r • eA a
        simp only [Algebra.smul_def, map_mul, hA] }
  let fC : C₁ ≃ₛₗ[RingHomClass.toRingHom eR] C₂ :=
    { __ := eC.toAddEquiv
      map_smul' := fun r a ↦ by
        change eC (r • a) = eR r • eC a
        simp only [Algebra.smul_def, map_mul, hC] }
  let e := TensorProduct.congr fA fC
  refine { __ := e.toAddEquiv, map_mul' := ?_ }
  intro z w
  change e (z * w) = e z * e w
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ => simp [add_mul, h₁, h₂]
  | tmul a c =>
    induction w using TensorProduct.inductionOn with
    | add w₁ w₂ h₁ h₂ => simp [mul_add, h₁, h₂]
    | tmul a' c' => simp [e, fA, fC, Algebra.TensorProduct.tmul_mul_tmul]

/-- The inverse of `tensorRingCongr` on a pure tensor. -/
theorem tensorRingCongr_symm_tmul {R₁ R₂ A₁ A₂ C₁ C₂ : Type*}
    [CommRing R₁] [CommRing R₂] [CommRing A₁] [CommRing A₂] [CommRing C₁] [CommRing C₂]
    [Algebra R₁ A₁] [Algebra R₁ C₁] [Algebra R₂ A₂] [Algebra R₂ C₂]
    (eR : R₁ ≃+* R₂) (eA : A₁ ≃+* A₂) (eC : C₁ ≃+* C₂)
    (hA : ∀ r, eA (algebraMap R₁ A₁ r) = algebraMap R₂ A₂ (eR r))
    (hC : ∀ r, eC (algebraMap R₁ C₁ r) = algebraMap R₂ C₂ (eR r)) (a : A₂) (c : C₂) :
    (tensorRingCongr eR eA eC hA hC).symm (a ⊗ₜ[R₂] c) = eA.symm a ⊗ₜ[R₁] eC.symm c := rfl

/-- A ring homomorphism is weakly étale if its composite with isomorphisms on both sides is. -/
theorem weaklyEtale_of_comp_ringEquiv {A A' T T' : Type*} [CommRing A] [CommRing A']
    [CommRing T] [CommRing T'] (f : A →+* T) (eA : A' ≃+* A) (eT : T ≃+* T')
    (h : @Algebra.WeaklyEtale A' T' _ _ ((eT.toRingHom.comp f).comp eA.toRingHom).toAlgebra) :
    @Algebra.WeaklyEtale A T _ _ f.toAlgebra := by
  let g := (eT.toRingHom.comp f).comp eA.toRingHom
  let : Algebra A' T' := g.toAlgebra
  let : Algebra A A' := eA.symm.toRingHom.toAlgebra
  let : Algebra A T' := (eT.toRingHom.comp f).toAlgebra
  have : IsScalarTower A A' T' := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change eT (f a) = eT (f (eA (eA.symm a)))
    rw [eA.apply_symm_apply]
  have : Algebra.Etale A A' :=
    Algebra.Etale.of_equiv (R := A) (A := A)
      { eA.symm with commutes' := fun _ ↦ rfl }
  have : Algebra.WeaklyEtale A T' := Algebra.WeaklyEtale.trans A A' T'
  let : Algebra A T := f.toAlgebra
  let : Algebra T' T := eT.symm.toRingHom.toAlgebra
  have : IsScalarTower A T' T := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change f a = eT.symm (eT (f a))
    rw [eT.symm_apply_apply]
  have : Algebra.Etale T' T :=
    Algebra.Etale.of_equiv (R := T') (A := T')
      { eT.symm with commutes' := fun _ ↦ rfl }
  exact Algebra.WeaklyEtale.trans A T' T

/-! ### Fibre products of weakly étale morphisms -/

/-- Let `U ⟶ X`, `V ⟶ Y` and `W ⟶ Z` be weakly étale morphisms that are compatible with morphisms to
`W` and `Z`. Then `U ×_W V ⟶ X ×_Z Y` is weakly étale. -/
theorem weaklyEtale_pullbackMap {U V W X Y Z : Scheme.{u}}
    (p : U ⟶ W) (q : V ⟶ W) (f : X ⟶ Z) (g : Y ⟶ Z)
    (a : U ⟶ X) (b : V ⟶ Y) (c : W ⟶ Z)
    (ha : p ≫ c = a ≫ f) (hb : q ≫ c = b ≫ g)
    [WeaklyEtale a] [WeaklyEtale b] [WeaklyEtale c] :
    WeaklyEtale (pullback.map p q f g a b c ha hb) := by
  have hmul : MorphismProperty.IsStableUnderComposition (@WeaklyEtale.{u}) :=
    (inferInstance :
      MorphismProperty.IsMultiplicative (@WeaklyEtale.{u})).toIsStableUnderComposition
  let j := pullback.mapDesc p q c
  let k := pullback.map (p ≫ c) (q ≫ c) f g a b (𝟙 Z)
    (by simpa using ha) (by simpa using hb)
  have hj : WeaklyEtale j :=
    MorphismProperty.of_isPullback (P := @WeaklyEtale)
      (pullback_map_diagonal_isPullback p q c) inferInstance
  have hk : WeaklyEtale k :=
    MorphismProperty.pullbackMap (P := @WeaklyEtale)
      (inferInstance : WeaklyEtale a) (inferInstance : WeaklyEtale b) ha hb
  have heq : pullback.map p q f g a b c ha hb = j ≫ k := by
    apply pullback.hom_ext <;>
      simp [j, k, pullback.mapDesc, pullback.map, Category.assoc]
  rw [heq]
  have := hj
  have := hk
  infer_instance

/-- Let `X' = X ×_Y Y'`, and let `U`, `V`, `V'`, `U'` be weakly étale over `X`, `Y`, `Y'`, `X'` and
form a commutative cube. Then `U' ⟶ U ×_V V'` is weakly étale. -/
theorem weaklyEtale_pullbackLift_of_cartesian_cube
    {X Y Y' X' U V V' U' : Scheme.{u}}
    {f : X ⟶ Y} {g : Y' ⟶ Y} {g' : X' ⟶ X} {f' : X' ⟶ Y'}
    (h : IsPullback g' f' f g)
    (p : U ⟶ V) (q : V' ⟶ V) (r : U' ⟶ U) (s : U' ⟶ V')
    (a : U ⟶ X) (b : V ⟶ Y) (c : V' ⟶ Y') (d : U' ⟶ X')
    (hp : p ≫ b = a ≫ f) (hq : q ≫ b = c ≫ g)
    (hr : r ≫ a = d ≫ g') (hs : s ≫ c = d ≫ f')
    (hrs : r ≫ p = s ≫ q)
    [WeaklyEtale a] [WeaklyEtale b] [WeaklyEtale c] [WeaklyEtale d] :
    WeaklyEtale (pullback.lift r s hrs) := by
  let j := pullback.map p q f g a c b hp hq ≫ h.isoPullback.inv
  have hj : WeaklyEtale j := by
    have := weaklyEtale_pullbackMap p q f g a c b hp hq
    exact inferInstanceAs (WeaklyEtale (pullback.map p q f g a c b hp hq ≫ h.isoPullback.inv))
  have hd : pullback.lift r s hrs ≫ j = d := by
    apply h.hom_ext
    · simpa [j, pullback.map, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc] using hr
    · simpa [j, pullback.map, Category.assoc, pullback.lift_snd,
        pullback.lift_snd_assoc] using hs
  have : WeaklyEtale (pullback.lift r s hrs ≫ j) := by rwa [hd]
  exact WeaklyEtale.of_comp _ j

/-- Let `X' = X ×_Y Y'`, and let `Spec A`, `Spec R`, `Spec C`, `Spec T` be weakly étale over `X`,
`Y`, `Y'`, `X'` and form a commutative cube. Then the ring homomorphism `A ⊗[R] C ⟶ T` is weakly
étale. -/
theorem tensorProductMap_weaklyEtale_of_cartesian_cube
    (R A C T : Type u) [CommRing R] [CommRing A] [CommRing C] [CommRing T]
    [Algebra R A] [Algebra R C]
    {X Y Y' X' : Scheme.{u}}
    {f : X ⟶ Y} {g : Y' ⟶ Y} {g' : X' ⟶ X} {f' : X' ⟶ Y'}
    (h : IsPullback g' f' f g)
    (a : Spec (.of A) ⟶ X) (b : Spec (.of R) ⟶ Y)
    (c : Spec (.of C) ⟶ Y') (d : Spec (.of T) ⟶ X')
    (hp : Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ b = a ≫ f)
    (hq : Spec.map (CommRingCat.ofHom (algebraMap R C)) ≫ b = c ≫ g)
    (φ : A ⊗[R] C →+* T)
    (hr : Spec.map (CommRingCat.ofHom
      (φ.comp Algebra.TensorProduct.includeLeftRingHom)) ≫ a = d ≫ g')
    (hs : Spec.map (CommRingCat.ofHom
      (φ.comp Algebra.TensorProduct.includeRight.toRingHom)) ≫ c = d ≫ f')
    [WeaklyEtale a] [WeaklyEtale b] [WeaklyEtale c] [WeaklyEtale d] :
    @Algebra.WeaklyEtale (A ⊗[R] C) T _ _ φ.toAlgebra := by
  let e := pullbackSpecIso R A C
  let k := Spec.map (CommRingCat.ofHom φ) ≫ e.inv
  have hk₁ : k ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom
      (φ.comp Algebra.TensorProduct.includeLeftRingHom)) := by
    rw [Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hk₂ : k ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom
      (φ.comp Algebra.TensorProduct.includeRight.toRingHom)) := by
    rw [AlgHom.toRingHom_eq_coe, Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
  rw [← hk₁] at hr
  rw [← hk₂] at hs
  have hk := weaklyEtale_pullbackLift_of_cartesian_cube h _ _ _ _ a b c d hp hq hr hs
    (by rw [Category.assoc k, Category.assoc k, pullback.condition])
  rw [show pullback.lift (k ≫ pullback.fst _ _) (k ≫ pullback.snd _ _) _ = k from
    pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)] at hk
  refine (weaklyEtale_specMap_iff (CommRingCat.ofHom φ)).mp ?_
  rw [show Spec.map (CommRingCat.ofHom φ) = k ≫ e.hom by simp [k]]
  infer_instance

/-- The preceding statement for rings `R`, `A`, `C` and `T` that are isomorphic to those of the cube
and may lie in another universe. -/
theorem weaklyEtale_of_cartesian_cube_of_ringEquiv {R A C T : Type*} [CommRing R] [CommRing A]
    [CommRing C] [CommRing T] [Algebra R A] [Algebra R C] (φ : A ⊗[R] C →+* T)
    {R' A' C' T' : Type u} [CommRing R'] [CommRing A'] [CommRing C'] [CommRing T']
    (eR : R ≃+* R') (eA : A ≃+* A') (eC : C ≃+* C') (eT : T ≃+* T')
    {X Y Y' X' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {g' : X' ⟶ X} {f' : X' ⟶ Y'}
    (h : IsPullback g' f' f g) (a : Spec (.of A') ⟶ X) (b : Spec (.of R') ⟶ Y)
    (c : Spec (.of C') ⟶ Y') (d : Spec (.of T') ⟶ X')
    (hp : Spec.map (CommRingCat.ofHom (eA.toRingHom.comp
      ((algebraMap R A).comp eR.symm.toRingHom))) ≫ b = a ≫ f)
    (hq : Spec.map (CommRingCat.ofHom (eC.toRingHom.comp
      ((algebraMap R C).comp eR.symm.toRingHom))) ≫ b = c ≫ g)
    (hr : Spec.map (CommRingCat.ofHom (eT.toRingHom.comp
      ((φ.comp Algebra.TensorProduct.includeLeftRingHom).comp eA.symm.toRingHom))) ≫ a = d ≫ g')
    (hs : Spec.map (CommRingCat.ofHom (eT.toRingHom.comp
      ((φ.comp Algebra.TensorProduct.includeRight.toRingHom).comp eC.symm.toRingHom))) ≫ c =
        d ≫ f')
    [WeaklyEtale a] [WeaklyEtale b] [WeaklyEtale c] [WeaklyEtale d] :
    @Algebra.WeaklyEtale (A ⊗[R] C) T _ _ φ.toAlgebra := by
  let _ : Algebra R' A' := (eA.toRingHom.comp ((algebraMap R A).comp eR.symm.toRingHom)).toAlgebra
  let _ : Algebra R' C' := (eC.toRingHom.comp ((algebraMap R C).comp eR.symm.toRingHom)).toAlgebra
  let e := tensorRingCongr eR eA eC
    (fun r ↦ (congrArg (fun z ↦ eA (algebraMap R A z)) (eR.symm_apply_apply r)).symm)
    (fun r ↦ (congrArg (fun z ↦ eC (algebraMap R C z)) (eR.symm_apply_apply r)).symm)
  refine weaklyEtale_of_comp_ringEquiv φ e.symm eT
    (tensorProductMap_weaklyEtale_of_cartesian_cube R' A' C' T' h a b c d hp hq _ ?_ ?_)
  · rw [← hr]
    refine congrArg (fun χ ↦ Spec.map (CommRingCat.ofHom χ) ≫ a) (RingHom.ext fun w ↦ ?_)
    exact congrArg (fun z ↦ eT (φ (eA.symm w ⊗ₜ z))) (map_one eC.symm)
  · rw [← hs]
    refine congrArg (fun χ ↦ Spec.map (CommRingCat.ofHom χ) ≫ c) (RingHom.ext fun w ↦ ?_)
    exact congrArg (fun z ↦ eT (φ (z ⊗ₜ eC.symm w))) (map_one eA.symm)

/-! ### Squares of étale charts -/

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `V` be an étale neighbourhood of a geometric point and `O` an open subset of `V` that
contains the chosen point. Then some affine open subscheme of `V` contained in `O` is an étale
neighbourhood. -/
theorem exists_affine_refinement {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {x : GeometricPoint B S hS X} (V : SmallEtaleNeighborhood x)
    (O : (neighborhoodChartScheme V).Opens) (hx : chartPoint B S hS X V ∈ O) :
    ∃ (W : SmallEtaleNeighborhood x) (j : W.chart.obj.left ⟶ V.chart.obj.left),
      IsAffine (neighborhoodChartScheme W) ∧
      _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map j) ∧
      W.chart.obj.hom = yoneda.map j ≫ V.chart.obj.hom ∧
      W.point ≫ j = V.point ∧
      Set.range ((BigFppfOver.toScheme B S hS).map j) ⊆ O := by
  obtain ⟨W, hW, hxW, hWO⟩ := exists_isAffineOpen_mem_and_subset hx
  refine ⟨chartOpenNeighborhood B S hS V W hxW, chartOpenOverι B S hS V.chart W, hW,
    inferInstanceAs (_root_.AlgebraicGeometry.IsOpenImmersion W.ι), rfl,
    chartOpenNeighborhood_point_comp B S hS V W hxW, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact hWO z.property

/-- Étale neighbourhoods of the images of a geometric point `x` of `X'` in the four corners of a
square of algebraic spaces, with morphisms between them that form a commutative square over the
given one and respect the chosen points. -/
structure PointedChartSquare {X Y X' Y' : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (g : Y' ⟶ Y) (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (x : GeometricPoint B S hS X'.1) where
  /-- The chart of `X`. -/
  U : SmallEtaleNeighborhood (geometricPointMap g'.hom x)
  /-- The chart of `Y`. -/
  V : SmallEtaleNeighborhood (geometricPointMap f.hom (geometricPointMap g'.hom x))
  /-- The chart of `X'`. -/
  U' : SmallEtaleNeighborhood x
  /-- The chart of `Y'`. -/
  V' : SmallEtaleNeighborhood (geometricPointMap f'.hom x)
  /-- The chart morphism over `f`. -/
  p : U.chart.obj.left ⟶ V.chart.obj.left
  /-- The chart morphism over `g`. -/
  q : V'.chart.obj.left ⟶ V.chart.obj.left
  /-- The chart morphism over `g'`. -/
  r : U'.chart.obj.left ⟶ U.chart.obj.left
  /-- The chart morphism over `f'`. -/
  s : U'.chart.obj.left ⟶ V'.chart.obj.left
  /-- The chart morphism `p` lies over `f`. -/
  hp : U.chart.obj.hom ≫ f.hom = yoneda.map p ≫ V.chart.obj.hom
  /-- The chart morphism `q` lies over `g`. -/
  hq : V'.chart.obj.hom ≫ g.hom = yoneda.map q ≫ V.chart.obj.hom
  /-- The chart morphism `r` lies over `g'`. -/
  hr : U'.chart.obj.hom ≫ g'.hom = yoneda.map r ≫ U.chart.obj.hom
  /-- The chart morphism `s` lies over `f'`. -/
  hs : U'.chart.obj.hom ≫ f'.hom = yoneda.map s ≫ V'.chart.obj.hom
  /-- The chart morphism `p` carries the chosen lift to the chosen lift. -/
  pp : U.point ≫ p = V.point
  /-- The chart morphism `q` carries the chosen lift to the chosen lift. -/
  pq : V'.point ≫ q = V.point
  /-- The chart morphism `r` carries the chosen lift to the chosen lift. -/
  pr : U'.point ≫ r = U.point
  /-- The chart morphism `s` carries the chosen lift to the chosen lift. -/
  ps : U'.point ≫ s = V'.point
  /-- The square of chart morphisms commutes. -/
  comm : r ≫ p = s ≫ q

/-- A commutative square of étale charts over a square of algebraic spaces, with a lift of the
geometric point `x` to the chart of the first corner, as a pointed square. -/
private def PointedChartSquare.ofCharts {X Y X' Y' : AlgebraicSpaces B S hS}
    {f : X ⟶ Y} {g : Y' ⟶ Y} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {x : GeometricPoint B S hS X'.1}
    (U : SmallEtale B S hS X.1) (V : SmallEtale B S hS Y.1) (U' : SmallEtale B S hS X'.1)
    (V' : SmallEtale B S hS Y'.1) (p : U.obj.left ⟶ V.obj.left) (q : V'.obj.left ⟶ V.obj.left)
    (r : U'.obj.left ⟶ U.obj.left) (s : U'.obj.left ⟶ V'.obj.left)
    (hp : U.obj.hom ≫ f.hom = yoneda.map p ≫ V.obj.hom)
    (hq : V'.obj.hom ≫ g.hom = yoneda.map q ≫ V.obj.hom)
    (hr : U'.obj.hom ≫ g'.hom = yoneda.map r ≫ U.obj.hom)
    (hs : U'.obj.hom ≫ f'.hom = yoneda.map s ≫ V'.obj.hom) (comm : r ≫ p = s ≫ q)
    (l : x.val.siteObject ⟶ U'.obj.left)
    (hl : U'.obj.hom.app (Opposite.op x.val.siteObject) l = x.val.value) :
    PointedChartSquare B S hS f g g' f' x :=
  have hU : U.obj.hom.app (Opposite.op x.val.siteObject)
      (l ≫ r : x.val.siteObject ⟶ U.obj.left) = (geometricPointMap g'.hom x).val.value :=
    (congrArg (fun t : yoneda.obj U'.obj.left ⟶ X.1 ↦ t.app (.op x.val.siteObject) l)
      hr).symm.trans (congrArg (g'.hom.app (.op x.val.siteObject)) hl)
  { U := ⟨U, l ≫ r, hU⟩
    V := ⟨V, (l ≫ r) ≫ p,
      (congrArg (fun t : yoneda.obj U.obj.left ⟶ Y.1 ↦ t.app (.op x.val.siteObject)
        (l ≫ r : x.val.siteObject ⟶ U.obj.left)) hp).symm.trans
          (congrArg (f.hom.app (.op x.val.siteObject)) hU)⟩
    U' := ⟨U', l, hl⟩
    V' := ⟨V', l ≫ s,
      (congrArg (fun t : yoneda.obj U'.obj.left ⟶ Y'.1 ↦ t.app (.op x.val.siteObject) l)
        hs).symm.trans (congrArg (f'.hom.app (.op x.val.siteObject)) hl)⟩
    p := p
    q := q
    r := r
    s := s
    hp := hp
    hq := hq
    hr := hr
    hs := hs
    pp := rfl
    pq := by
      change (l ≫ s) ≫ q = (l ≫ r) ≫ p
      rw [Category.assoc, ← comm, Category.assoc]
    pr := rfl
    ps := rfl
    comm := comm }

/-- Let `X' = X ×_Y Y'`. Each geometric point of `X'` has a square of étale neighbourhoods that is a
fibre square of schemes. -/
theorem exists_pointedChartSquare {X Y X' Y' : AlgebraicSpaces B S hS}
    {f : X ⟶ Y} {g : Y' ⟶ Y} {g' : X' ⟶ X} {f' : X' ⟶ Y'}
    (h : IsPullback g' f' f g) (x : GeometricPoint B S hS X'.1) :
    ∃ C : PointedChartSquare B S hS f g g' f' x,
      IsPullback ((BigFppfOver.toScheme B S hS).map C.r)
        ((BigFppfOver.toScheme B S hS).map C.s)
        ((BigFppfOver.toScheme B S hS).map C.p)
        ((BigFppfOver.toScheme B S hS).map C.q) := by
  have hmul := isMultiplicative_presheaf_etale B S hS
  obtain ⟨U, V, U', V', p, q, r, s, v, a, b, c, hc, hap, hbq, hcr, hcs,
    -, hv, -, ha, -, hb, hcS, hcE⟩ := exists_compatible_etale_charts B S hS f g
  have hpb := AlgebraicSpaces.isPullback_hom B S hS h
  have hsnd {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (k : Z ⟶ Y.obj) :=
    presheaf_of_isPullback B S hS (IsPullback.of_hasPullback v k) hv
  have hcE' := MorphismProperty.RespectsIso.postcomp _ hpb.isoPullback.inv c hcE
  obtain ⟨l, hl⟩ := exists_chartLift_of_isSurjective B S hS X'.1 X'.2
    ⟨CostructuredArrow.mk (c ≫ hpb.isoPullback.inv), hcE'⟩
    (isSurjective_of_presheafSurjective B S hS _
      (MorphismProperty.RespectsIso.postcomp _ hpb.isoPullback.inv c hcS)) x
  have hp : (a ≫ pullback.snd v f.hom) ≫ f.hom = yoneda.map p ≫ v := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hap]
  have hq : (b ≫ pullback.snd v g.hom) ≫ g.hom = yoneda.map q ≫ v := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hbq]
  have hr : (c ≫ hpb.isoPullback.inv) ≫ g'.hom = yoneda.map r ≫ a ≫ pullback.snd v f.hom :=
    (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) hpb.isoPullback_inv_fst).trans hcr)
  have hs : (c ≫ hpb.isoPullback.inv) ≫ f'.hom = yoneda.map s ≫ b ≫ pullback.snd v g.hom :=
    (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) hpb.isoPullback_inv_snd).trans hcs)
  have hrs : r ≫ p = s ≫ q := (BigFppfOver.toScheme B S hS).map_injective
    (by simpa only [Functor.map_comp] using hc.w)
  exact ⟨.ofCharts B S hS
    ⟨CostructuredArrow.mk (a ≫ pullback.snd v f.hom), hmul.comp_mem _ _ ha (hsnd f.hom)⟩
    ⟨CostructuredArrow.mk v, hv⟩ ⟨CostructuredArrow.mk (c ≫ hpb.isoPullback.inv), hcE'⟩
    ⟨CostructuredArrow.mk (b ≫ pullback.snd v g.hom), hmul.comp_mem _ _ hb (hsnd g.hom)⟩
    p q r s hp hq hr hs hrs l hl, hc⟩

/-- Let `a ≫ p = b ≫ j`, where `j` is an open immersion. The image of `a` lies in the inverse image
under `p` of the range of `j`. -/
private theorem map_apply_mem_preimage_opensRange {𝒞 : Type*} [Category 𝒞] (F : 𝒞 ⥤ Scheme.{u})
    {T A B C : 𝒞} (a : T ⟶ A) (b : T ⟶ B) (p : A ⟶ C) (j : B ⟶ C)
    [_root_.AlgebraicGeometry.IsOpenImmersion (F.map j)] (h : a ≫ p = b ≫ j) (z : F.obj T) :
    F.map a z ∈ F.map p ⁻¹ᵁ (F.map j).opensRange :=
  ⟨F.map b z, by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← F.map_comp, ← F.map_comp, h]⟩

/-- Let `U ⟶ CU` and `V ⟶ CV` be morphisms, the second a monomorphism, and let `p : U ⟶ V` lie over
`CU ⟶ CV`. If `CU ⟶ CV` respects two given points, then so does `p`. -/
private theorem point_comp_of_refinement {𝒞 : Type*} [Category 𝒞] {T U V CU CV : 𝒞}
    {u : T ⟶ U} {v : T ⟶ V} {cu : T ⟶ CU} {cv : T ⟶ CV} {jU : U ⟶ CU} {jV : V ⟶ CV}
    {p : U ⟶ V} {cp : CU ⟶ CV} [Mono jV] (hp : p ≫ jV = jU ≫ cp) (hu : u ≫ jU = cu)
    (hv : v ≫ jV = cv) (hc : cu ≫ cp = cv) : u ≫ p = v := by
  apply (cancel_mono jV).mp
  rw [Category.assoc, hp, ← Category.assoc, hu, hc, hv]

/-- Let `p : U ⟶ V` lie over a morphism `CU ⟶ CV` over `A ⟶ B`. Then `p` lies over `A ⟶ B`. -/
private theorem hom_comp_of_refinement {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (F : 𝒞 ⥤ 𝒟)
    {U V CU CV : 𝒞} {A B : 𝒟} {uh : F.obj U ⟶ A} {vh : F.obj V ⟶ B} {cuh : F.obj CU ⟶ A}
    {cvh : F.obj CV ⟶ B} {f : A ⟶ B} {jU : U ⟶ CU} {jV : V ⟶ CV} {p : U ⟶ V} {cp : CU ⟶ CV}
    (hp : p ≫ jV = jU ≫ cp) (hu : uh = F.map jU ≫ cuh) (hv : vh = F.map jV ≫ cvh)
    (hc : cuh ≫ f = F.map cp ≫ cvh) : uh ≫ f = F.map p ≫ vh := by
  rw [hu, hv, Category.assoc, hc, ← Category.assoc, ← F.map_comp, ← hp, F.map_comp,
    Category.assoc]

/-- Let `U ⟶ V` be a morphism of étale neighbourhoods of `x` and `f x` over `f`, and let `W ⟶ V` be
an open immersion of étale neighbourhoods. Every open subset of `U` that contains the chosen point
contains an affine étale neighbourhood that maps to `W`. -/
private theorem exists_affine_refinement_comp_eq {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {x : GeometricPoint B S hS X} {y : GeometricPoint B S hS Y} (U : SmallEtaleNeighborhood x)
    {V W : SmallEtaleNeighborhood y} (p : U.chart.obj.left ⟶ V.chart.obj.left)
    (j : W.chart.obj.left ⟶ V.chart.obj.left)
    (hj : _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map j))
    {u : x.val.siteObject ⟶ U.chart.obj.left} (hu : u = U.point)
    {w : x.val.siteObject ⟶ W.chart.obj.left} (hw : u ≫ p = w ≫ j)
    (O : (neighborhoodChartScheme U).Opens) (hO : chartPoint B S hS X U ∈ O) :
    ∃ (U' : SmallEtaleNeighborhood x) (i : U'.chart.obj.left ⟶ U.chart.obj.left)
      (p' : U'.chart.obj.left ⟶ W.chart.obj.left), IsAffine (neighborhoodChartScheme U') ∧
        _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map i) ∧
        U'.chart.obj.hom = yoneda.map i ≫ U.chart.obj.hom ∧ U'.point ≫ i = U.point ∧
        Set.range ((BigFppfOver.toScheme B S hS).map i) ⊆ O ∧ p' ≫ j = i ≫ p := by
  subst hu
  obtain ⟨U', i, h₁, h₂, h₃, h₄, h₅⟩ := exists_affine_refinement B S hS U
    (O ⊓ (BigFppfOver.toScheme B S hS).map p ⁻¹ᵁ
      ((BigFppfOver.toScheme B S hS).map j).opensRange)
    ⟨hO, map_apply_mem_preimage_opensRange _ _ _ _ _ hw _⟩
  obtain ⟨p', hp'⟩ := BigFppfOver.exists_factor_of_range_le j hj (i ≫ p) (by
    rintro _ ⟨z, rfl⟩
    exact (h₅ ⟨z, rfl⟩).2)
  exact ⟨U', i, p', h₁, h₂, h₃, h₄, fun z hz ↦ (h₅ hz).1, hp'⟩

/-- A functor maps commutative squares to commutative squares. -/
private theorem map_sq {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (F : 𝒞 ⥤ 𝒟) {A₁ A₂ A₃ A₄ : 𝒞}
    {a : A₁ ⟶ A₂} {b : A₂ ⟶ A₄} {c : A₁ ⟶ A₃} {d : A₃ ⟶ A₄} (h : a ≫ b = c ≫ d) :
    F.map a ≫ F.map b = F.map c ≫ F.map d := by
  rw [← F.map_comp, h, F.map_comp]

/-- Let `X' = X ×_Y Y'`. Each geometric point of `X'` has a square of étale neighbourhoods `U'`,
`U`, `V`, `V'` in which `U`, `V` and `V'` are affine and `U' ⟶ U ×_V V'` is weakly étale. -/
theorem exists_affine_pointedChartSquare {X Y X' Y' : AlgebraicSpaces B S hS}
    {f : X ⟶ Y} {g : Y' ⟶ Y} {g' : X' ⟶ X} {f' : X' ⟶ Y'}
    (h : IsPullback g' f' f g) (x : GeometricPoint B S hS X'.1) :
    ∃ C : PointedChartSquare B S hS f g g' f' x,
      IsAffine (neighborhoodChartScheme C.U) ∧
      IsAffine (neighborhoodChartScheme C.V) ∧
      IsAffine (neighborhoodChartScheme C.V') ∧
      WeaklyEtale (pullback.lift (f := (BigFppfOver.toScheme B S hS).map C.p)
        (g := (BigFppfOver.toScheme B S hS).map C.q)
        ((BigFppfOver.toScheme B S hS).map C.r)
        ((BigFppfOver.toScheme B S hS).map C.s)
        (by simpa only [Functor.map_comp] using
          congrArg (BigFppfOver.toScheme B S hS).map C.comm)) := by
  obtain ⟨C, hC⟩ := exists_pointedChartSquare B S hS h x
  let H := BigFppfOver.toScheme B S hS
  obtain ⟨V, jV, hV, hjV, hjVc, hjVp, -⟩ := exists_affine_refinement B S hS C.V ⊤ trivial
  have _ : Mono jV := H.mono_of_mono_map inferInstance
  obtain ⟨U, jU, p, hU, hjU, hjUc, hjUp, -, hp⟩ := exists_affine_refinement_comp_eq B S hS C.U C.p
    jV hjV rfl (C.pp.trans hjVp.symm) ⊤ trivial
  have _ : Mono jU := H.mono_of_mono_map inferInstance
  obtain ⟨V', jV', q, hV', hjV', hjV'c, hjV'p, -, hq⟩ := exists_affine_refinement_comp_eq B S hS
    C.V' C.q jV hjV rfl (C.pq.trans hjVp.symm) ⊤ trivial
  have _ : Mono jV' := H.mono_of_mono_map inferInstance
  obtain ⟨U', jU', r, -, hjU', hjU'c, hjU'p, hO, hr⟩ := exists_affine_refinement_comp_eq B S hS
    C.U' C.r jU hjU rfl (C.pr.trans hjUp.symm) (H.map C.s ⁻¹ᵁ (H.map jV').opensRange)
    (map_apply_mem_preimage_opensRange H _ _ _ _ (C.ps.trans hjV'p.symm) _)
  obtain ⟨s, hs⟩ := BigFppfOver.exists_factor_of_range_le jV' hjV' (jU' ≫ C.s)
    (Set.range_subset_iff.2 fun z ↦ hO ⟨z, rfl⟩)
  have hcomm : r ≫ p = s ≫ q := (cancel_mono jV).mp (by
    simp only [Category.assoc, hp, hq, reassoc_of% hr, reassoc_of% hs, C.comm])
  exact ⟨{
    U := U, V := V, U' := U', V' := V', p := p, q := q, r := r, s := s, comm := hcomm
    hp := hom_comp_of_refinement yoneda hp hjUc hjVc C.hp
    hq := hom_comp_of_refinement yoneda hq hjV'c hjVc C.hq
    hr := hom_comp_of_refinement yoneda hr hjU'c hjUc C.hr
    hs := hom_comp_of_refinement yoneda hs hjU'c hjV'c C.hs
    pp := point_comp_of_refinement hp hjUp hjVp C.pp
    pq := point_comp_of_refinement hq hjV'p hjVp C.pq
    pr := point_comp_of_refinement hr hjU'p hjUp C.pr
    ps := point_comp_of_refinement hs hjU'p hjV'p C.ps }, hU, hV, hV',
    weaklyEtale_pullbackLift_of_cartesian_cube hC _ _ _ _ (H.map jU) (H.map jV) (H.map jV')
      (H.map jU') (map_sq H hp) (map_sq H hq) (map_sq H hr) (map_sq H hs) (map_sq H hcomm)⟩

/-! ### Homomorphisms of étale local rings on spectra -/

/-- On global sections, the morphism `Spec 𝒪^sh ⟶ X` is the map to the stalk followed by the map to
its strict henselization. -/
theorem strictHenselizationToBase_appTop (E : BigEtaleSite.{u}) (X : Scheme.{u})
    (hX : E.Contains X) (x : _root_.AlgebraicGeometry.GeometricPoint X) :
    (strictHenselizationToBase E X hX x).appTop ≫
        (Scheme.ΓSpecIso (.of ↥(_root_.AlgebraicGeometry.etaleLocalRing E X hX x))).hom =
      X.presheaf.germ ⊤ (x.hom (closedPoint x.residueField)) trivial ≫
        CommRingCat.ofHom (structureSheafStalkFromLocalRing E X hX x) := by
  simp only [strictHenselizationToBase, Scheme.Hom.comp_appTop,
    Scheme.fromSpecStalk_appTop, Category.assoc]
  simp only [homOfLE_refl, op_id, Scheme.ΓSpecIso_naturality]
  rw [(Spec (X.presheaf.stalk (x.hom (closedPoint x.residueField)))).presheaf.map_id]
  simp only [Category.id_comp]
  exact congrArg (X.presheaf.germ ⊤ (x.hom (closedPoint x.residueField)) trivial ≫ ·)
    ((Scheme.ΓSpecIso (X.presheaf.stalk
      (x.hom (closedPoint x.residueField)))).inv_hom_id_assoc
      (CommRingCat.ofHom (structureSheafStalkFromLocalRing E X hX x)))

/-- Let `U` and `V` be étale neighbourhoods of geometric points `x` and `y`, with `V` affine, and `k
: U ⟶ V` a morphism. Let `ψ` be a homomorphism from the étale local ring at `y` to that at `x` that
maps the germ of a global section of `V` to the germ of its pullback to `U`. Then the morphism of
spectra given by `ψ` lies over `k`. -/
theorem spec_etaleLocalRingGerm_comp {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    {x : GeometricPoint B S hS F} {y : GeometricPoint B S hS G}
    (U : SmallEtaleNeighborhood x) (V : SmallEtaleNeighborhood y)
    (k : U.chart.obj.left ⟶ V.chart.obj.left)
    (ψ : etaleLocalRing B S hS G y →+* etaleLocalRing B S hS F x)
    (hψ : ∀ a, ψ (etaleLocalRingGerm B S hS G y (Opposite.op V) a) =
      etaleLocalRingGerm B S hS F x (Opposite.op U)
        (((BigFppfOver.toScheme B S hS).map k).appTop a))
    (E : BigEtaleSite.{u}) (hU : E.Contains (neighborhoodChartScheme U))
    (hV : E.Contains (neighborhoodChartScheme V))
    [IsAffine (neighborhoodChartScheme V)] :
    Spec.map (CommRingCat.ofHom ((etaleLocalRingEquivChart hF U E hU).1.toRingHom.comp
          (ψ.comp (etaleLocalRingEquivChart hG V E hV).1.symm.toRingHom))) ≫
        strictHenselizationToBase E (neighborhoodChartScheme V) hV (chartGeometricPoint V) =
      strictHenselizationToBase E (neighborhoodChartScheme U) hU (chartGeometricPoint U) ≫
        (BigFppfOver.toScheme B S hS).map k := by
  let eU := (etaleLocalRingEquivChart hF U E hU).1
  let eV := (etaleLocalRingEquivChart hG V E hV).1
  apply ext_of_isAffine
  apply (cancel_mono (Scheme.ΓSpecIso (.of ↥(_root_.AlgebraicGeometry.etaleLocalRing E
    (neighborhoodChartScheme U) hU (chartGeometricPoint U)))).hom).mp
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Category.assoc,
    Scheme.ΓSpecIso_naturality, ← Category.assoc, strictHenselizationToBase_appTop]
  simp only [Category.assoc]
  rw [strictHenselizationToBase_appTop]
  apply ConcreteCategory.hom_ext
  intro a
  have hu := (etaleLocalRingEquivChart hF U E hU).2.1
    (((BigFppfOver.toScheme B S hS).map k).appTop a)
  have hv := (etaleLocalRingEquivChart hG V E hV).2.1 a
  change eU (ψ (eV.symm ((structureSheafStalkFromLocalRing E
      (neighborhoodChartScheme V) hV (chartGeometricPoint V))
        ((neighborhoodChartScheme V).presheaf.germ ⊤
          ((chartGeometricPoint V).hom
            (closedPoint (chartGeometricPoint V).residueField))
          trivial a)))) =
    (structureSheafStalkFromLocalRing E
      (neighborhoodChartScheme U) hU (chartGeometricPoint U))
        ((neighborhoodChartScheme U).presheaf.germ ⊤
          ((chartGeometricPoint U).hom
            (closedPoint (chartGeometricPoint U).residueField))
          trivial (((BigFppfOver.toScheme B S hS).map k).appTop a))
  rw [← hv, ← hu]
  change eU (ψ (eV.symm (eV _))) = eU _
  rw [eV.symm_apply_apply]
  exact congrArg eU (hψ a)

/-- Let `U ⟶ V` be a morphism of étale neighbourhoods over a morphism `f` of algebraic spaces, with
`V` affine. Then the morphism of spectra of étale local rings given by `f` lies over `U ⟶ V`. -/
theorem spec_etaleLocalRingMap_comp {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G)
    (x : GeometricPoint B S hS F) (U : SmallEtaleNeighborhood x)
    (V : SmallEtaleNeighborhood (geometricPointMap f x))
    (k : U.chart.obj.left ⟶ V.chart.obj.left)
    (hk : U.chart.obj.hom ≫ f = yoneda.map k ≫ V.chart.obj.hom)
    (hx : U.point ≫ k = V.point)
    (E : BigEtaleSite.{u}) (hU : E.Contains (neighborhoodChartScheme U))
    (hV : E.Contains (neighborhoodChartScheme V))
    [IsAffine (neighborhoodChartScheme V)] :
    Spec.map (CommRingCat.ofHom ((etaleLocalRingEquivChart hF U E hU).1.toRingHom.comp
          ((etaleLocalRingMap hF f x).comp
            (etaleLocalRingEquivChart hG V E hV).1.symm.toRingHom))) ≫
        strictHenselizationToBase E (neighborhoodChartScheme V) hV (chartGeometricPoint V) =
      strictHenselizationToBase E (neighborhoodChartScheme U) hU (chartGeometricPoint U) ≫
        (BigFppfOver.toScheme B S hS).map k :=
  spec_etaleLocalRingGerm_comp B S hS hF hG U V k (etaleLocalRingMap hF f x)
    (fun a ↦ (RingHom.congr_fun
      (etaleLocalRingMap_isEtaleLocalRingMap hF f x U V k hk hx) a).symm) E hU hV

/-- Equal morphisms give the same homomorphism of étale local rings, up to the identification of the
étale local rings at the equal image points. -/
theorem etaleLocalRingMap_eq_of_hom_eq {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) {m m' : F ⟶ G} (hm : m = m')
    (x : GeometricPoint B S hS F) :
    etaleLocalRingMap hF m x =
      (etaleLocalRingMap hF m' x).comp
        (eqToHom (congrArg (fun t : F ⟶ G ↦
          etaleLocalRing B S hS G (geometricPointMap t x)) hm)).hom := by
  subst hm
  simp

/-- Let `a = b ≫ c`, and let `U ⟶ V` be a morphism of étale neighbourhoods over `c`. The
homomorphism of étale local rings given by `c` maps the germ of a global section of `V` to the germ
of its pullback to `U`. -/
theorem etaleLocalRingMap_comp_eqToHom_germ {X Y Z : AlgebraicSpaces B S hS}
    (a : X ⟶ Y) (b : X ⟶ Z) (c : Z ⟶ Y) (habc : a = b ≫ c)
    (x : GeometricPoint B S hS X.1)
    (U : SmallEtaleNeighborhood (geometricPointMap b.hom x))
    (V : SmallEtaleNeighborhood (geometricPointMap a.hom x))
    (k : U.chart.obj.left ⟶ V.chart.obj.left)
    (hk : U.chart.obj.hom ≫ c.hom = yoneda.map k ≫ V.chart.obj.hom)
    (hx : U.point ≫ k = V.point) (s : Γ(neighborhoodChartScheme V, ⊤)) :
    ((etaleLocalRingMap Z.2 c.hom (geometricPointMap b.hom x)).comp
        (eqToHom (congrArg (fun t : X ⟶ Y ↦
          etaleLocalRing B S hS Y.1 (geometricPointMap t.hom x)) habc)).hom)
        (etaleLocalRingGerm B S hS Y.1 (geometricPointMap a.hom x) (Opposite.op V) s) =
      etaleLocalRingGerm B S hS Z.1 (geometricPointMap b.hom x) (Opposite.op U)
        (((BigFppfOver.toScheme B S hS).map k).appTop s) := by
  subst habc
  exact (RingHom.congr_fun (etaleLocalRingMap_isEtaleLocalRingMap Z.2 c.hom
    (geometricPointMap b.hom x) U V k hk hx) s).symm

/-! ### The étale local ring of a fibre product -/

/-- Homomorphisms from `A` and `C` to `T` that agree on `R` give one from `A ⊗[R] C` to `T`. -/
private theorem exists_tensorProduct_ringHom {R A C T : Type*} [CommRing R] [CommRing A]
    [CommRing C] [CommRing T] [Algebra R A] [Algebra R C] (γ : A →+* T) (δ : C →+* T)
    (h : ∀ r, γ (algebraMap R A r) = δ (algebraMap R C r)) :
    ∃ φ : A ⊗[R] C →+* T, φ.comp Algebra.TensorProduct.includeLeftRingHom = γ ∧
      φ.comp Algebra.TensorProduct.includeRight.toRingHom = δ := by
  let _ : Algebra R T := (γ.comp (algebraMap R A)).toAlgebra
  let φ := Algebra.TensorProduct.lift ({ γ with commutes' := fun _ ↦ rfl } : A →ₐ[R] T)
    ({ δ with commutes' := fun r ↦ (h r).symm } : C →ₐ[R] T) fun _ _ ↦ Commute.all _ _
  refine ⟨φ.toRingHom, RingHom.ext fun a ↦ ?_, RingHom.ext fun c ↦ ?_⟩
  · change γ a * δ 1 = γ a
    rw [map_one, mul_one]
  · change γ 1 * δ c = δ c
    rw [map_one, one_mul]

/-- Let `C` be a square of étale neighbourhoods as in `exists_affine_pointedChartSquare`. A
homomorphism from the tensor product of the étale local rings of `X` and `Y'` over that of `Y` to
that of `X'` is weakly étale if it is given by `X' ⟶ X` and `X' ⟶ Y'`. -/
private theorem weaklyEtale_of_pointedChartSquare {X' X Y' Y : AlgebraicSpaces B S hS}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} {x : GeometricPoint B S hS X'.1}
    (C : PointedChartSquare B S hS f g g' f' x) [IsAffine (neighborhoodChartScheme C.U)]
    [IsAffine (neighborhoodChartScheme C.V)] [IsAffine (neighborhoodChartScheme C.V')]
    (hC : WeaklyEtale (pullback.lift (f := (BigFppfOver.toScheme B S hS).map C.p)
      (g := (BigFppfOver.toScheme B S hS).map C.q) ((BigFppfOver.toScheme B S hS).map C.r)
      ((BigFppfOver.toScheme B S hS).map C.s) (by
        simpa only [Functor.map_comp] using congrArg (BigFppfOver.toScheme B S hS).map C.comm)))
    {β : etaleLocalRing B S hS Y.1 (geometricPointMap f.hom (geometricPointMap g'.hom x)) →+*
      etaleLocalRing B S hS Y'.1 (geometricPointMap f'.hom x)} :
    letI := (etaleLocalRingMap X.2 f.hom (geometricPointMap g'.hom x)).toAlgebra
    letI := β.toAlgebra
    ∀ φ : TensorProduct
        ↥(etaleLocalRing B S hS Y.1 (geometricPointMap f.hom (geometricPointMap g'.hom x)))
        ↥(etaleLocalRing B S hS X.1 (geometricPointMap g'.hom x))
        ↥(etaleLocalRing B S hS Y'.1 (geometricPointMap f'.hom x)) →+*
        ↥(etaleLocalRing B S hS X'.1 x),
      (∀ a, β (etaleLocalRingGerm B S hS Y.1 _ (Opposite.op C.V) a) =
        etaleLocalRingGerm B S hS Y'.1 _ (Opposite.op C.V')
          (((BigFppfOver.toScheme B S hS).map C.q).appTop a)) →
      φ.comp Algebra.TensorProduct.includeLeftRingHom = etaleLocalRingMap X'.2 g'.hom x →
      φ.comp Algebra.TensorProduct.includeRight.toRingHom = etaleLocalRingMap X'.2 f'.hom x →
      @Algebra.WeaklyEtale _ _ _ _ φ.toAlgebra := by
  intro φ hβ hl hr
  let _ := (etaleLocalRingMap X.2 f.hom (geometricPointMap g'.hom x)).toAlgebra
  let _ := β.toAlgebra
  let E := bigEtaleSiteOfFppfSite B
  have hU : E.Contains (neighborhoodChartScheme C.U) := C.U.chart.obj.left.left.property
  have hV : E.Contains (neighborhoodChartScheme C.V) := C.V.chart.obj.left.left.property
  have hV' : E.Contains (neighborhoodChartScheme C.V') := C.V'.chart.obj.left.left.property
  have hU' : E.Contains (neighborhoodChartScheme C.U') := C.U'.chart.obj.left.left.property
  have _ := weaklyEtale_strictHenselizationToBase E _ hU (chartGeometricPoint C.U)
  have _ := weaklyEtale_strictHenselizationToBase E _ hV (chartGeometricPoint C.V)
  have _ := weaklyEtale_strictHenselizationToBase E _ hV' (chartGeometricPoint C.V')
  have _ := weaklyEtale_strictHenselizationToBase E _ hU' (chartGeometricPoint C.U')
  have hr₁ := spec_etaleLocalRingMap_comp B S hS X'.2 X.2 g'.hom x C.U' C.U C.r C.hr C.pr E hU' hU
  have hs₁ := spec_etaleLocalRingMap_comp B S hS X'.2 Y'.2 f'.hom x C.U' C.V' C.s C.hs C.ps E
    hU' hV'
  rw [← hl] at hr₁
  rw [← hr] at hs₁
  exact weaklyEtale_of_cartesian_cube_of_ringEquiv φ (etaleLocalRingEquivChart Y.2 C.V E hV).1
    (etaleLocalRingEquivChart X.2 C.U E hU).1 (etaleLocalRingEquivChart Y'.2 C.V' E hV').1
    (etaleLocalRingEquivChart X'.2 C.U' E hU').1 (IsPullback.of_hasPullback _ _) _ _ _ _
    (spec_etaleLocalRingMap_comp B S hS X.2 Y.2 f.hom _ C.U C.V C.p C.hp C.pp E hU hV)
    (spec_etaleLocalRingGerm_comp B S hS Y'.2 Y.2 C.V' C.V C.q β hβ E hV' hV)
    (hr₁.trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm.trans
      (Category.assoc _ _ _).symm))
    (hs₁.trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).symm.trans
      (Category.assoc _ _ _).symm))

/-- Let `X' = X ×_Y Y'` and let `x'` be a geometric point of `X'`. The homomorphism from the tensor
product of the étale local rings of `X` and `Y'` over that of `Y`, at the images of `x'`, to the
étale local ring of `X'` at `x'` is weakly étale. -/
theorem cartesian_etaleStalk_tensor_weaklyEtale {X' X Y' Y : AlgebraicSpaces B S hS}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (hpb : IsPullback g' f' f g) (x' : GeometricPoint B S hS X'.1) :
    let h : geometricPointMap f.hom (geometricPointMap g'.hom x') =
        geometricPointMap g.hom (geometricPointMap f'.hom x') :=
      congrArg (fun k : X' ⟶ Y ↦ geometricPointMap k.hom x') hpb.w
    letI : Algebra
        ↥(etaleLocalRing B S hS Y.1 (geometricPointMap f.hom (geometricPointMap g'.hom x')))
        ↥(etaleLocalRing B S hS X.1 (geometricPointMap g'.hom x')) :=
      (etaleLocalRingMap X.2 f.hom (geometricPointMap g'.hom x')).toAlgebra
    letI : Algebra
        ↥(etaleLocalRing B S hS Y.1 (geometricPointMap f.hom (geometricPointMap g'.hom x')))
        ↥(etaleLocalRing B S hS Y'.1 (geometricPointMap f'.hom x')) :=
      ((eqToHom (congrArg (etaleLocalRing B S hS Y.1) h) ≫
        CommRingCat.ofHom
          (etaleLocalRingMap Y'.2 g.hom (geometricPointMap f'.hom x'))).hom).toAlgebra
    ∃ φ : TensorProduct
        ↥(etaleLocalRing B S hS Y.1 (geometricPointMap f.hom (geometricPointMap g'.hom x')))
        ↥(etaleLocalRing B S hS X.1 (geometricPointMap g'.hom x'))
        ↥(etaleLocalRing B S hS Y'.1 (geometricPointMap f'.hom x')) →+*
        ↥(etaleLocalRing B S hS X'.1 x'),
      φ.comp Algebra.TensorProduct.includeLeftRingHom = etaleLocalRingMap X'.2 g'.hom x' ∧
        φ.comp Algebra.TensorProduct.includeRight.toRingHom =
          etaleLocalRingMap X'.2 f'.hom x' ∧
        @Algebra.WeaklyEtale _ _ _ _ φ.toAlgebra := by
  intro h
  let _ := (etaleLocalRingMap X.2 f.hom (geometricPointMap g'.hom x')).toAlgebra
  let _ := (eqToHom (congrArg (etaleLocalRing B S hS Y.1) h) ≫ CommRingCat.ofHom
    (etaleLocalRingMap Y'.2 g.hom (geometricPointMap f'.hom x'))).hom.toAlgebra
  obtain ⟨φ, hl, hr⟩ := exists_tensorProduct_ringHom (etaleLocalRingMap X'.2 g'.hom x')
    (etaleLocalRingMap X'.2 f'.hom x') fun z ↦
      ((RingHom.congr_fun (etaleLocalRingMap_comp X'.2 X.2 g'.hom f.hom x') z).trans
        (RingHom.congr_fun (etaleLocalRingMap_eq_of_hom_eq B S hS X'.2
          (congrArg (fun k : X' ⟶ Y ↦ k.hom) hpb.w) x') z)).trans
        (RingHom.congr_fun (etaleLocalRingMap_comp X'.2 Y'.2 f'.hom g.hom x') _).symm
  refine ⟨φ, hl, hr, ?_⟩
  obtain ⟨C, _, _, _, hC⟩ := exists_affine_pointedChartSquare B S hS hpb x'
  exact weaklyEtale_of_pointedChartSquare B S hS C hC φ
    (fun a ↦ etaleLocalRingMap_comp_eqToHom_germ B S hS (g' ≫ f) f' g hpb.w x'
      C.V' C.V C.q C.hq C.pq a) hl hr

/-- Let `X' = X ×_Y Y'`. Each étale local ring of `X'` is flat over the tensor product of those of
`X` and `Y'` over that of `Y`. -/
theorem cartesian_etaleStalk_tensor_flat {X' X Y' Y : AlgebraicSpaces B S hS}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (hpb : IsPullback g' f' f g) (x' : GeometricPoint B S hS X'.1) :
    IsEtaleStalkTensorFlat g' f' f g hpb x' := by
  obtain ⟨φ, hl, hr, hw⟩ := cartesian_etaleStalk_tensor_weaklyEtale B S hS g' f' f g hpb x'
  refine ⟨φ, hl, hr, ?_⟩
  let := φ.toAlgebra
  exact RingHom.flat_algebraMap_iff.mpr hw.flat

end AlgebraicGeometry.Space

end
