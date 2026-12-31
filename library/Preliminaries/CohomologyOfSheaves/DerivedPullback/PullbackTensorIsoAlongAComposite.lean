/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackTensorIsoAlongAComposite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorOnModels

/-!
# The isomorphism of derived pullback and tensor product on K-flat complexes, and composites

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of ringed spaces. For K-flat complexes `K` and `L`, the
isomorphism `Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L` is determined by its composites with the morphisms
to `f^* Tot(K ⊗ L)`. An abstract criterion deduces its compatibility with composition from the one
for complexes.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.tensorComparison_comp_of_models`: the criterion.
* `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso_hom_app_comp_rightComparison`: the
  characterization of the isomorphism for K-flat complexes.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.SheafOfModules.KFlatPullback (kFlat_modulePullback)
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.DerivedPullbackTensor

universe u

/-! ### A criterion for compatibility with composition -/

/-- For isomorphisms `l` and `r` with the same target, `l` followed by the inverse of `r` and by `r`
is `l`. -/
private lemma trans_symm_hom_comp {C : Type*} [Category C] {V W Z : C} (l : V ⟶ Z) (r : W ⟶ Z)
    [IsIso l] [IsIso r] : (asIso l ≪≫ (asIso r).symm).hom ≫ r = l := by
  change (l ≫ inv r) ≫ r = l
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Four composable morphisms with the last one inverse to a given isomorphism: the inverse moves to
the other side of an equation. -/
lemma comp_eq_of_comp_inv {C : Type*} [Category C] {V W Z₁ Z₂ Z₃ Z₄ : C}
    (p : V ⟶ W) (q : W ⟶ Z₁) (r : Z₁ ⟶ Z₂) (i : Z₂ ⟶ Z₃) (h : Z₃ ⟶ Z₂)
    (l₁ : V ⟶ Z₄) (l₂ : Z₄ ⟶ Z₃)
    (hih : i ≫ h = 𝟙 Z₂) (hkey : p ≫ q ≫ r ≫ i = l₁ ≫ l₂) :
    p ≫ q ≫ r = l₁ ≫ l₂ ≫ h := by
  have hcancel : (p ≫ q ≫ r ≫ i) ≫ h = p ≫ q ≫ r := by
    rw [Category.assoc, Category.assoc, Category.assoc, hih, Category.comp_id]
  rw [← hcancel, hkey, Category.assoc]

/-- Let `Pg`, `Pf` and `Ph` be functors with a natural transformation `c : Pg ⋙ Pf ⟶ Ph`, and let
`t_g`, `t_f` and `t_h` be their comparisons with bifunctors `TZ`, `TY` and `TX`. Suppose that at a
pair of objects these are given by morphisms to objects for which the comparisons are compatible
with `c`, and that two of the morphisms are monomorphisms. Then the comparisons `t_g`, `t_f` and
`t_h` are compatible with `c` at the pair. -/
theorem tensorComparison_comp_of_models
    {CZ CY CX : Type*} [Category CZ] [Category CY] [Category CX]
    {TZ : CZ × CZ ⥤ CZ} {TY : CY × CY ⥤ CY} {TX : CX × CX ⥤ CX}
    {Pg : CZ ⥤ CY} {Pf : CY ⥤ CX} {Ph : CZ ⥤ CX}
    (c : Pg ⋙ Pf ⟶ Ph)
    (tg : TZ ⋙ Pg ⟶ Pg.prod Pg ⋙ TY) (tf : TY ⋙ Pf ⟶ Pf.prod Pf ⋙ TX)
    (th : TZ ⋙ Ph ⟶ Ph.prod Ph ⋙ TX)
    (A B : CZ)
    {A₁ B₁ : CY} {A₂ B₂ A₃ B₃ : CX}
    {a : Pg.obj A ⟶ A₁} {b : Pg.obj B ⟶ B₁}
    {a' : Pf.obj A₁ ⟶ A₂} {b' : Pf.obj B₁ ⟶ B₂}
    {a'' : Ph.obj A ⟶ A₃} {b'' : Ph.obj B ⟶ B₃}
    {κ : A₂ ⟶ A₃} {κ' : B₂ ⟶ B₃}
    {MZ : CZ} {MY MY' : CY} {MX MX' MX₀ NX NX' : CX}
    {s : TZ.obj (A, B) ⟶ MZ}
    {m : Pg.obj MZ ⟶ MY} {β : MY ⟶ MY'} {cmpY : TY.obj (A₁, B₁) ⟶ MY'}
    {m' : Pf.obj MY' ⟶ MX} {β' : MX ⟶ MX'} {cmpX : TX.obj (A₂, B₂) ⟶ MX'}
    {m₀ : Pf.obj MY ⟶ MX₀} {β₀ : MX₀ ⟶ MX}
    {m'' : Ph.obj MZ ⟶ NX} {β'' : NX ⟶ NX'} {cmpX' : TX.obj (A₃, B₃) ⟶ NX'}
    {κM : MX₀ ⟶ NX} {κT : MX' ⟶ NX'}
    (hmono : Mono (TX.map (a'' ×ₘ b''))) (hmono' : Mono cmpX')
    (hA : c.app A ≫ a'' = Pf.map a ≫ a' ≫ κ)
    (hB : c.app B ≫ b'' = Pf.map b ≫ b' ≫ κ')
    (hM : c.app MZ ≫ m'' = Pf.map m ≫ m₀ ≫ κM)
    (hν : Pf.map β ≫ m' = m₀ ≫ β₀)
    (hcmp : TX.map (κ ×ₘ κ') ≫ cmpX' = cmpX ≫ κT)
    (hg : tg.app (A, B) ≫ TY.map (a ×ₘ b) ≫ cmpY = Pg.map s ≫ m ≫ β)
    (hf : tf.app (A₁, B₁) ≫ TX.map (a' ×ₘ b') ≫ cmpX = Pf.map cmpY ≫ m' ≫ β')
    (hh : th.app (A, B) ≫ TX.map (a'' ×ₘ b'') ≫ cmpX' = Ph.map s ≫ m'' ≫ β'')
    (hβ : κM ≫ β'' = β₀ ≫ β' ≫ κT) :
    c.app (TZ.obj (A, B)) ≫ th.app (A, B) =
      Pf.map (tg.app (A, B)) ≫ tf.app (Pg.obj A, Pg.obj B) ≫
        TX.map (c.app A ×ₘ c.app B) := by
  have htf := tf.naturality (a ×ₘ b)
  change Pf.map (TY.map (a ×ₘ b)) ≫ _ = _ ≫ TX.map (Pf.map a ×ₘ Pf.map b) at htf
  have hpair : (c.app A ×ₘ c.app B) ≫ (a'' ×ₘ b'') =
      (Pf.map a ×ₘ Pf.map b) ≫ (a' ×ₘ b') ≫ (κ ×ₘ κ') := by
    ext
    · exact hA
    · exact hB
  apply (cancel_mono (TX.map (a'' ×ₘ b''))).1
  apply (cancel_mono cmpX').1
  simp only [Category.assoc]
  rw [hh, ← TX.map_comp_assoc, hpair]
  simp only [TX.map_comp, Category.assoc]
  rw [hcmp, ← reassoc_of% htf, reassoc_of% hf]
  simp only [← Pf.map_comp_assoc]
  rw [hg]
  simp only [Pf.map_comp, Category.assoc]
  rw [reassoc_of% hν, ← c.naturality_assoc]
  simp only [Functor.comp_map]
  rw [reassoc_of% hM]
  simp only [hβ]

/-! ### The isomorphism on K-flat complexes -/

attribute [local instance] HasDerivedCategory.standard

attribute [local implicit_reducible] DCAG.KFlat.modulePullback
  CategoryTheory.sheafCompose AlgebraicGeometry.SheafedSpace.sheaf
  TopCat.Sheaf TopCat.Presheaf.IsSheaf structureSheafRing
  DCAG.SheafOfModules.Tensor.ringSheaf

section Models

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- For K-flat complexes `K` and `L`, the morphism `K ⊗^L L ⟶ Tot(K ⊗ L)` is an isomorphism. -/
theorem isIso_derivedToTensorNatTrans_app (W : RingedSpace.{u, u})
    [HasSheafify (Opens.grothendieckTopology W.carrier) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology W.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules W) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat W K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat W L) :
    IsIso ((derivedToTensorNatTrans W).app (K, L)) := by
  have h : (derivedToTensorNatTrans W).app (K, L) =
      (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct W.sheaf).toTensor K L :=
    rfl
  rw [h, (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
    W.sheaf).toTensor_eq_comparison K L hK hL]
  exact Iso.isIso_hom _

/-- For K-flat complexes `K` and `L`, the isomorphism `Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L` followed
by the morphism `Lf^* K ⊗^L Lf^* L ⟶ f^* Tot(K ⊗ L)` is the morphism
`Lf^*(K ⊗^L L) ⟶ f^* Tot(K ⊗ L)`. -/
theorem derivedPullbackTensorIso_hom_app_comp_rightComparison
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y L) :
    (derivedPullbackTensorIso f).hom.app
          (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≫
        (rightComparison f).app (K, L) =
      (leftComparison f).app (K, L) := by
  have hl := isIso_leftComparison_app f K L hK hL
  have hr := isIso_rightComparison_app f K L hK hL
  rw [derivedPullbackTensorIso_hom_app_of_kFlat f K L hK hL]
  exact trans_symm_hom_comp ((leftComparison f).app (K, L)) ((rightComparison f).app (K, L))

/-- For K-flat complexes `K` and `L`, the isomorphism `Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L` followed
by the morphism to `Tot(f^* K ⊗ f^* L)` is the morphism `Lf^*(K ⊗^L L) ⟶ f^* Tot(K ⊗ L)` followed by
the isomorphism `f^* Tot(K ⊗ L) ≅ Tot(f^* K ⊗ f^* L)`. -/
theorem derivedPullbackTensorIso_hom_app_comp_derivedToTensor
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y L) :
    (derivedPullbackTensorIso f).hom.app
          (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≫
        (Functor.uncurry.obj
              (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)).map
            ((derivedPullbackNatTrans f).app K ×ₘ (derivedPullbackNatTrans f).app L) ≫
          (derivedToTensorNatTrans X).app
            ((pullbackComplex f).obj K, (pullbackComplex f).obj L) =
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).map
          ((derivedToTensorNatTrans Y).app (K, L)) ≫
        (derivedPullbackNatTrans f).app
            ((totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)).obj (K, L)) ≫
          DerivedCategory.Q.map ((pullbackTensorComplexNatIso f).hom.app (K, L)) := by
  have hih : DerivedCategory.Q.map ((pullbackTensorComplexNatIso f).inv.app (K, L)) ≫
      DerivedCategory.Q.map ((pullbackTensorComplexNatIso f).hom.app (K, L)) = 𝟙 _ :=
    (DerivedCategory.Q.mapIso ((pullbackTensorComplexNatIso f).app (K, L))).inv_hom_id
  have hkey : (derivedPullbackTensorIso f).hom.app
          (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≫
        (Functor.uncurry.obj
              (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)).map
            ((derivedPullbackNatTrans f).app K ×ₘ (derivedPullbackNatTrans f).app L) ≫
          (derivedToTensorNatTrans X).app
              ((pullbackComplex f).obj K, (pullbackComplex f).obj L) ≫
            DerivedCategory.Q.map ((pullbackTensorComplexNatIso f).inv.app (K, L)) =
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).map
          ((derivedToTensorNatTrans Y).app (K, L)) ≫
        (derivedPullbackNatTrans f).app
          ((totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)).obj (K, L)) :=
    derivedPullbackTensorIso_hom_app_comp_rightComparison f K L hK hL
  exact comp_eq_of_comp_inv _ _ _ _ _ _ _ hih hkey

end Models

/-! ### Monomorphisms for K-flat complexes -/

section Composite

variable {X Y Z : RingedSpace.{u, u}} (f : X ⟶ Y) (g : Y ⟶ Z)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- For K-flat complexes `K` and `L`, the derived tensor product of the comparisons
`L(f ≫ g)^* K ⟶ (f ≫ g)^* K` and `L(f ≫ g)^* L ⟶ (f ≫ g)^* L` is a monomorphism. -/
theorem mono_derivedTensor_map_derivedPullbackNatTrans_app
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z L) :
    Mono ((Functor.uncurry.obj
        (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)).map
      ((derivedPullbackNatTrans (f ≫ g)).app K ×ₘ
        (derivedPullbackNatTrans (f ≫ g)).app L)) := by
  have hiK := isIso_derivedPullbackNatTrans_app (f ≫ g) K hK
  have hiL := isIso_derivedPullbackNatTrans_app (f ≫ g) L hL
  have hprod : IsIso ((derivedPullbackNatTrans (f ≫ g)).app K ×ₘ
      (derivedPullbackNatTrans (f ≫ g)).app L) := by
    rw [isIso_prod_iff]
    exact ⟨hiK, hiL⟩
  infer_instance

/-- For K-flat complexes `K` and `L`, the morphism `(f ≫ g)^* K ⊗^L (f ≫ g)^* L ⟶ Tot((f ≫ g)^* K ⊗
(f ≫ g)^* L)` is a monomorphism. -/
theorem mono_derivedToTensorNatTrans_app_pullbackComplex
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z L) :
    Mono ((derivedToTensorNatTrans X).app
      ((pullbackComplex (f ≫ g)).obj K, (pullbackComplex (f ≫ g)).obj L)) := by
  have := isIso_derivedToTensorNatTrans_app X ((pullbackComplex (f ≫ g)).obj K)
    ((pullbackComplex (f ≫ g)).obj L)
    (kFlat_modulePullback (f ≫ g) K hK)
    (kFlat_modulePullback (f ≫ g) L hL)
  infer_instance

end Composite

end DCAG.Cohomology.DerivedPullbackTensor

end
