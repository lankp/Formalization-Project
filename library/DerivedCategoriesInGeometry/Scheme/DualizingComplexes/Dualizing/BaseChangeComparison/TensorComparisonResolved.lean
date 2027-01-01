/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/TensorComparisonResolved.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Dualizing.BaseChangeComparison.TensorComparisonChainIdentity
public import Preliminaries.MoreOnAlgebra.TensorBaseChangeMorEqLax.LaxIdentification
public import Preliminaries.MoreOnAlgebra.TensorComparisonFactors

/-!
# The base change morphism of the right adjoint of restriction of scalars

Let `A` and `R'` be Tor independent algebras over `R` and `A' = A ⊗_R R'`. Restricted to `R'`, the
base change morphism `RHom_R(A, K) ⊗ᴸ_A A' ⟶ RHom_{R'}(A', K ⊗ᴸ_R R')` is the base change morphism
of `RHom_R(A, K)`, up to isomorphisms of source and target. The projection formulas over `R` and
over `R'` are computed with a K-flat resolution of `A` and its base change, at a K-flat complex.

## Main results

* `Dualizing.exists_restrictScalars_map_derivedHomBaseChange_app_eq`: the statement on the base
  change morphisms.

## Notation

* `ι'`, `res'`: the inclusion `R' ⟶ A ⊗_R R'` and the restriction of scalars along it.
* `bcR'[K]`, `bcA[K]`: the base changes of a complex `K` to `R'` and to `A`.
* `tens'`: the derived tensor product over `R'`.
* `p'`: the base change of the resolution `p`.

## References

* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits DCAG.DerivedHom
open CochainComplex.DerivedExtensionScalars CochainComplex.DerivedTensor
open scoped ChangeOfRings

attribute [local instance] HasDerivedCategory.standard

namespace Dualizing

universe uR uA uRp v

attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] extendScalarsAdditiveOfRingHom

variable {R : Type uR} {A : Type uA} {R' : Type uRp} [CommRing R] [CommRing A] [CommRing R']
  [Algebra R A] [Algebra R R']
  (hTor : RingTheory.TorIndependence.TorIndependent R A R')
  (baseChangeR :
    DerivedCategory (ModuleCat.{max v uR uA uRp} R) ⥤
      DerivedCategory (ModuleCat.{max v uR uA uRp} R'))
  (comparisonR :
    DerivedCategory.Q ⋙ baseChangeR ⟶
      (ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  (baseChangeA :
    DerivedCategory (ModuleCat.{max v uR uA uRp} A) ⥤
      DerivedCategory (ModuleCat.{max v uR uA uRp} (TensorProduct R A R')))
  (comparisonA :
    DerivedCategory.Q ⋙ baseChangeA ⟶
      (ModuleCat.extendScalars.{uA, max uA uRp, max v uR uA uRp}
        (algebraMap A (TensorProduct R A R'))).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  (Ff : DerivedCategory (ModuleCat.{max v uR uA uRp} R) ⥤
    DerivedCategory (ModuleCat.{max v uR uA uRp} A))
  (alphaf : DerivedCategory.Q ⋙ Ff ⟶
    (ModuleCat.extendScalars.{uR, uA, max v uR uA uRp}
      (algebraMap R A)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  (Fi : DerivedCategory (ModuleCat.{max v uR uA uRp} R') ⥤
    DerivedCategory (ModuleCat.{max v uR uA uRp} (TensorProduct R A R')))
  (alphai : DerivedCategory.Q ⋙ Fi ⟶
    (ModuleCat.extendScalars.{uRp, max uA uRp, max v uR uA uRp}
      (Algebra.TensorProduct.includeRight :
        R' →ₐ[R] TensorProduct R A R').toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)

variable [hf : Ff.IsLeftDerivedFunctor alphaf
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} R) (ComplexShape.up ℤ))]
  [hA : baseChangeA.IsLeftDerivedFunctor comparisonA
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} A) (ComplexShape.up ℤ))]
  [hR : baseChangeR.IsLeftDerivedFunctor comparisonR
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} R) (ComplexShape.up ℤ))]
  [hi : Fi.IsLeftDerivedFunctor alphai
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} R') (ComplexShape.up ℤ))]

open DerivedCategory (Q)

/-- The inclusion `R' ⟶ A ⊗_R R'`. -/
local macro "ι'" : term =>
  `((Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom)

/-- The base change of a complex from `R` to `R'`. -/
local macro "bcR'[" K:term "]" : term => do
  let [r, r', a, w] := [`uR, `uRp, `uA, `v].map Lean.mkIdent | Lean.Macro.throwUnsupported
  `(((ModuleCat.extendScalars.{$r, $r', max $w $r $a $r'} (algebraMap R R')).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj $K)

/-- The base change of a complex from `R` to `A`. -/
local macro "bcA[" K:term "]" : term => do
  let [r, r', a, w] := [`uR, `uRp, `uA, `v].map Lean.mkIdent | Lean.Macro.throwUnsupported
  `(((ModuleCat.extendScalars.{$r, $a, max $w $r $a $r'} (algebraMap R A)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj $K)

/-- The derived tensor product over `R'`. -/
local macro "tens'" : term => do
  let [r, r', a, w] := [`uR, `uRp, `uA, `v].map Lean.mkIdent | Lean.Macro.throwUnsupported
  `((derivedHomAdjunctionOverRing.{$r', max $w $r $a $r', max $w $r $a $r' + 1} R').tensor)

/-- The restriction of scalars from `A ⊗_R R'` to `R'`. -/
local macro "res'" : term => do
  let [r, r', a, w] := [`uR, `uRp, `uA, `v].map Lean.mkIdent | Lean.Macro.throwUnsupported
  `(ModuleCat.restrictScalars.{max $w $r $a $r'} ι')

variable (P : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ)
  (hP : CochainComplex.KFlat.{uR, max (max v uRp) uR uA} P)
  (p : P ⟶ algebraComplex.{max v uRp} (algebraMap R A)) [QuasiIso p]

/-- The base change of the resolution `p` of `A`, a resolution of `A ⊗_R R'`. -/
local macro "p'" : term => do
  let [r, r', a, w] := [`uR, `uRp, `uA, `v].map Lean.mkIdent | Lean.Macro.throwUnsupported
  `(baseChangeResolution.{$r, $a, $r', $w} baseChangeR comparisonR baseChangeA comparisonA P p)

section Abstract

variable {C : Type*} [Category C]

/-- The relations `H1` to `H11` imply this equality of composites. -/
private theorem tensorComparison_source_half
    {X0 X1 S S' T1 T1' T2 T3 T3' E1 E3 B1 B2 B3 B4 G1 G2 : C}
    (n1 : X0 ⟶ X1) (n2 : X1 ⟶ S) (μA : S ⟶ T1) (l2 : T1 ⟶ T2) (l3 : T2 ⟶ T3)
    (m1 : X1 ⟶ S') (μP : S' ⟶ T1') (bcRtm : T1' ⟶ T1)
    (m2 : S' ⟶ X1) (d2 : X1 ⟶ X0) (qe : X0 ⟶ E1) (tkInv : E1 ⟶ T1')
    (bdTC : T1' ⟶ B1) (bk : B1 ⟶ B2) (bχ : B2 ⟶ B3) (bUf : B3 ⟶ B4) (bUa : B4 ⟶ T2)
    (θN : B4 ⟶ T3') (r1 : T3' ⟶ T3)
    (bUfh : B4 ⟶ B3) (αgN : B3 ⟶ G1) (qτ : G1 ⟶ G2) (invT : G2 ⟶ T3')
    (αgA : B2 ⟶ E3) (q3 : E3 ⟶ G1) (αgP : B1 ⟶ E1) (q2 : E1 ⟶ E3)
    (H1 : n2 ≫ μA = m1 ≫ μP ≫ bcRtm)
    (H2 : μP = m2 ≫ d2 ≫ qe ≫ tkInv)
    (H3 : n1 ≫ m1 ≫ m2 ≫ d2 = 𝟙 X0)
    (H4 : bcRtm ≫ l2 = bdTC ≫ bk ≫ bχ ≫ bUf ≫ bUa)
    (H6 : bUa ≫ l3 = θN ≫ r1)
    (H7 : θN = (bUfh ≫ αgN ≫ qτ) ≫ invT)
    (H8 : bUf ≫ bUfh = 𝟙 B3)
    (H9 : bχ ≫ αgN = αgA ≫ q3)
    (H10 : bk ≫ αgA = αgP ≫ q2)
    (H11 : (tkInv ≫ bdTC) ≫ αgP = 𝟙 E1) :
    n1 ≫ n2 ≫ μA ≫ l2 ≫ l3 = qe ≫ q2 ≫ q3 ≫ qτ ≫ invT ≫ r1 := by
  rw [reassoc_of% H1, H2]
  simp only [Category.assoc]
  rw [reassoc_of% H3, reassoc_of% H4, H6, H7]
  simp only [Category.assoc]
  rw [reassoc_of% H8, reassoc_of% H9, reassoc_of% H10, reassoc_of% H11]

/-- The relations `H14` to `H21` imply this equality of composites. -/
private theorem tensorComparison_target_half
    {T3 T3' T4 T5 X0 X1 Y3 Z1 Z1' Z2 Z3 W1 V1 G2 : C}
    (r1 : T3' ⟶ T3) (l4 : T3 ⟶ T4) (l5 : T4 ⟶ T5) (o1 : T5 ⟶ X1) (o2 : X1 ⟶ X0)
    (o3 : X0 ⟶ Y3)
    (c1 : T3' ⟶ Z1) (cl : Z1 ⟶ Z1') (ci : Z1' ⟶ T4) (fK : T4 ⟶ Z3)
    (pK' : Z3 ⟶ W1) (t1 : W1 ⟶ T5)
    (s1 : Z3 ⟶ Z2) (s2 : Z2 ⟶ V1) (s3 : V1 ⟶ Y3) (s4 : Y3 ⟶ X0) (s5 : X0 ⟶ X1)
    (s6 : X1 ⟶ W1) (cri : Z1' ⟶ Z2) (u1 : Z1 ⟶ G2) (q5 : G2 ⟶ V1)
    (H14 : r1 ≫ l4 = c1 ≫ cl ≫ ci)
    (H15 : l5 = fK ≫ pK' ≫ t1)
    (H16 : pK' = s1 ≫ s2 ≫ s3 ≫ s4 ≫ s5 ≫ s6)
    (H17 : ci ≫ fK ≫ s1 = cri)
    (H18 : s6 ≫ t1 ≫ o1 = 𝟙 X1)
    (H19 : s5 ≫ o2 = 𝟙 X0)
    (H20 : s4 ≫ o3 = 𝟙 Y3)
    (H21 : cl ≫ cri ≫ s2 = u1 ≫ q5) :
    r1 ≫ l4 ≫ l5 ≫ o1 ≫ o2 ≫ o3 = c1 ≫ u1 ≫ q5 ≫ s3 := by
  rw [reassoc_of% H14, H15, H16]
  simp only [Category.assoc]
  rw [reassoc_of% H18, reassoc_of% H19, H20, reassoc_of% H17, reassoc_of% H21]
  simp only [Category.comp_id]

/-- The composite of the equalities `Hs` and `Ht` along `r1`, if `invT ≫ c1 ≫ u1 = 𝟙`. -/
private theorem tensorComparison_full
    {X0 X1 S T1 T2 T3 T3' E1 E3 G1 G2 T4 T5 Y3 Z1 V1 : C}
    (n1 : X0 ⟶ X1) (n2 : X1 ⟶ S) (μA : S ⟶ T1) (l2 : T1 ⟶ T2) (l3 : T2 ⟶ T3)
    (l4 : T3 ⟶ T4) (l5 : T4 ⟶ T5) (o1 : T5 ⟶ X1) (o2 : X1 ⟶ X0) (o3 : X0 ⟶ Y3)
    (qe : X0 ⟶ E1) (q2 : E1 ⟶ E3) (q3 : E3 ⟶ G1) (qτ : G1 ⟶ G2) (invT : G2 ⟶ T3')
    (r1 : T3' ⟶ T3) (c1 : T3' ⟶ Z1) (u1 : Z1 ⟶ G2) (q5 : G2 ⟶ V1) (s3 : V1 ⟶ Y3)
    (Hs : n1 ≫ n2 ≫ μA ≫ l2 ≫ l3 = qe ≫ q2 ≫ q3 ≫ qτ ≫ invT ≫ r1)
    (Ht : r1 ≫ l4 ≫ l5 ≫ o1 ≫ o2 ≫ o3 = c1 ≫ u1 ≫ q5 ≫ s3)
    (H22 : invT ≫ c1 ≫ u1 = 𝟙 G2) :
    n1 ≫ n2 ≫ μA ≫ (l2 ≫ l3 ≫ l4 ≫ l5) ≫ o1 ≫ o2 ≫ o3 = qe ≫ q2 ≫ q3 ≫ qτ ≫ q5 ≫ s3 := by
  have : n1 ≫ n2 ≫ μA ≫ (l2 ≫ l3 ≫ l4 ≫ l5) ≫ o1 ≫ o2 ≫ o3 =
      (n1 ≫ n2 ≫ μA ≫ l2 ≫ l3) ≫ l4 ≫ l5 ≫ o1 ≫ o2 ≫ o3 := by simp only [Category.assoc]
  rw [this, Hs]
  simp only [Category.assoc]
  rw [Ht, reassoc_of% H22]

/-- If `n2 ≫ g ≫ o1 = 𝟙` and `n1 ≫ o2 = 𝟙`, then `n1 ≫ n2 ≫ g ≫ o1 ≫ o2 ≫ o3 = o3`. -/
private theorem tensorComparison_rhs
    {X0 X1 S T5 Y3 : C} (n1 : X0 ⟶ X1) (n2 : X1 ⟶ S) (g : S ⟶ T5) (o1 : T5 ⟶ X1)
    (o2 : X1 ⟶ X0) (o3 : X0 ⟶ Y3) (H23 : n2 ≫ g ≫ o1 = 𝟙 X1) (H24 : n1 ≫ o2 = 𝟙 X0) :
    n1 ≫ n2 ≫ g ≫ o1 ≫ o2 ≫ o3 = o3 := by
  rw [reassoc_of% H23, reassoc_of% H24]

/-- If `u ≫ u' = 𝟙`, `σ ≫ cR = cL` with `cR` an isomorphism, and `cL = u' ≫ a ≫ b`, then
`u ≫ σ = a ≫ b ≫ inv cR`. -/
private theorem tensorComparison_conj {X X' Y W W' : C} (u : X ⟶ X') (u' : X' ⟶ X)
    (hu : u ≫ u' = 𝟙 X) (σ : X' ⟶ Y) (cR : Y ⟶ W) [IsIso cR] (cL : X' ⟶ W) (a : X ⟶ W') (b : W' ⟶ W)
    (hσc : σ ≫ cR = cL) (hcL : cL = u' ≫ a ≫ b) :
    u ≫ σ = a ≫ b ≫ inv cR := by
  rw [← cancel_mono cR, Category.assoc, Category.assoc, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id, hσc, hcL, ← Category.assoc u u', hu, Category.id_comp]

/-- If an isomorphism `c` factors as `x ≫ y ≫ z` and `z ≫ zi = 𝟙`, then `inv c ≫ x ≫ y = zi`. -/
private theorem inv_comp_comp_eq {X Y Z W : C} (c : X ⟶ W) [hc : IsIso c] (x : X ⟶ Y) (y : Y ⟶ Z)
    (z : Z ⟶ W) (zi : W ⟶ Z) (h : c = x ≫ y ≫ z) (hz : z ≫ zi = 𝟙 Z) :
    inv c ≫ x ≫ y = zi := by
  have : inv c ≫ x ≫ y = inv c ≫ (x ≫ y ≫ z) ≫ zi := by
    simp only [Category.assoc]
    rw [hz, Category.comp_id]
  rw [this, ← h, IsIso.inv_hom_id_assoc]

/-- If `a ≫ b = c ≫ m` and `m ≫ mi = 𝟙`, then `c = a ≫ b ≫ mi`. -/
private theorem eq_comp_of_comp_eq {X Y Z W : C} (c : X ⟶ Y) (a : X ⟶ Z) (b : Z ⟶ W) (m : Y ⟶ W)
    (mi : W ⟶ Y) (hm : m ≫ mi = 𝟙 Y) (h : a ≫ b = c ≫ m) : c = a ≫ b ≫ mi := by
  rw [reassoc_of% h, hm, Category.comp_id]

/-- If `c ≫ q' = m ≫ θ` with `c` and `q'` isomorphisms, then `(inv c ≫ m) ≫ θ ≫ inv q' = 𝟙`,
written with `bi = m` and `bh = inv q'`. -/
private theorem tensorComparison_alg {X Y Z W : C} (c : X ⟶ Y) [IsIso c] (q' : Y ⟶ W)
    [hq : IsIso q'] (m : X ⟶ Z) (θ : Z ⟶ W) (bi : X ⟶ Z) (bh : W ⟶ Y)
    (h : c ≫ q' = m ≫ θ) (hbi : bi = m)
    (hbh : bh = inv q') : (inv c ≫ bi) ≫ θ ≫ bh = 𝟙 Y := by
  rw [hbi, hbh, Category.assoc, ← Category.assoc m, ← h]
  simp

/-- Split epimorphisms `n1`, `n2` on the left and split monomorphisms `o1`, `o2`, `o3` on the right
cancel: an equality `n1 ≫ n2 ≫ a1 ≫ a2 ≫ o1 ≫ o2 ≫ o3 = n1 ≫ n2 ≫ b ≫ o1 ≫ o2 ≫ o3` implies `a1 ≫ a2
= b`. -/
private theorem comp_eq_of_split_comp_eq {X0 X1 S T T5 Y1 Y2 Y3 : C} (n1 : X0 ⟶ X1) (n2 : X1 ⟶ S)
    (a1 : S ⟶ T) (a2 : T ⟶ T5) (b : S ⟶ T5) (o1 : T5 ⟶ Y1) (o2 : Y1 ⟶ Y2) (o3 : Y2 ⟶ Y3)
    (m1 : X1 ⟶ X0) (m2 : S ⟶ X1) (h1 : m1 ≫ n1 = 𝟙 X1) (h2 : m2 ≫ n2 = 𝟙 S)
    (k1 : Y1 ⟶ T5) (k2 : Y2 ⟶ Y1) (k3 : Y3 ⟶ Y2) (j1 : o1 ≫ k1 = 𝟙 T5) (j2 : o2 ≫ k2 = 𝟙 Y1)
    (j3 : o3 ≫ k3 = 𝟙 Y2)
    (h : n1 ≫ n2 ≫ a1 ≫ a2 ≫ o1 ≫ o2 ≫ o3 = n1 ≫ n2 ≫ b ≫ o1 ≫ o2 ≫ o3) : a1 ≫ a2 = b := by
  have := congrArg (fun t ↦ m2 ≫ m1 ≫ t ≫ k3 ≫ k2 ≫ k1) h
  simp only [Category.assoc] at this
  simpa only [reassoc_of% h1, reassoc_of% h2, j1, reassoc_of% j2, reassoc_of% j3,
    Category.comp_id, Category.id_comp] using this

/-- For functors `H : B ⥤ D` and `G : D ⥤ E`, the composite of the images under `G` of
`x`, `H.map y`, `H.map y'`, `z`, `w`, `t` is `G.map (x ≫ H.map (y ≫ y') ≫ z ≫ w ≫ t)`. -/
private theorem map_comp_map_map_comp {B D E : Type*} [Category B] [Category D] [Category E]
    (G : D ⥤ E) (H : B ⥤ D) {a0 a4 a5 a6 : D} {b1 b2 b3 : B}
    (x : a0 ⟶ H.obj b1) (y : b1 ⟶ b2) (y' : b2 ⟶ b3) (z : H.obj b3 ⟶ a4) (w : a4 ⟶ a5)
    (t : a5 ⟶ a6) :
    G.map x ≫ G.map (H.map y) ≫ G.map (H.map y') ≫ G.map z ≫ G.map w ≫ G.map t =
      G.map (x ≫ H.map (y ≫ y') ≫ z ≫ w ≫ t) := by
  simp only [Functor.map_comp, Category.assoc]

end Abstract

/-- For a functor `F` on a product and morphisms `f`, `g` with `f.1 ≫ g.1 = 𝟙` and `f.2 ≫ g.2 = 𝟙`,
`F.map f ≫ F.map g = 𝟙`. -/
private theorem map_prod_comp_eq_id {C D E : Type*} [Category C] [Category D] [Category E]
    (F : C × D ⥤ E) {X Y : C × D} (f : X ⟶ Y) (g : Y ⟶ X) (h₁ : f.1 ≫ g.1 = 𝟙 X.1)
    (h₂ : f.2 ≫ g.2 = 𝟙 X.2) : F.map f ≫ F.map g = 𝟙 _ := by
  rw [← F.map_comp, show f ≫ g = 𝟙 X from Prod.ext h₁ h₂, F.map_id]

/-- For `f`, `g` as in `map_prod_comp_eq_id` and an isomorphism `c : F.obj X ≅ Z`, the composite
`c.inv ≫ F.map f ≫ F.map g ≫ c.hom` is the identity. -/
private theorem inv_comp_map_prod_comp_hom {C D E : Type*} [Category C] [Category D] [Category E]
    (F : C × D ⥤ E) {X Y : C × D} (f : X ⟶ Y) (g : Y ⟶ X) (h₁ : f.1 ≫ g.1 = 𝟙 X.1)
    (h₂ : f.2 ≫ g.2 = 𝟙 X.2) {Z : E} (c : F.obj X ≅ Z) :
    c.inv ≫ F.map f ≫ F.map g ≫ c.hom = 𝟙 Z := by
  rw [reassoc_of% map_prod_comp_eq_id F f g h₁ h₂, c.inv_hom_id]

/-- Naturality of the base change of the derived tensor product in the resolution `p` of `A`. -/
private theorem tensor_map_comp_derivedTensorBaseChange
    (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ)
    [IsIso (comparisonR.app K)] [IsIso (comparisonR.app P)] :
    (tens').map ((CategoryTheory.inv (comparisonR.app K),
        CategoryTheory.inv (comparisonR.app P) ≫
          baseChangeR.map (algebraResolutionIso.{max v uRp} (algebraMap R A) P p).inv) :
        (Q.obj bcR'[K], Q.obj bcR'[P]) ⟶ (baseChangeR.obj (Q.obj K),
          baseChangeR.obj (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A)))) ≫
    derivedTensorBaseChange.{uR, uRp, max v uA} (algebraMap R R') baseChangeR comparisonR
      (Q.obj K) (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A)) =
    (tens').map ((CategoryTheory.inv (comparisonR.app K), CategoryTheory.inv (comparisonR.app P)) :
        (Q.obj bcR'[K], Q.obj bcR'[P]) ⟶ (baseChangeR.obj (Q.obj K), baseChangeR.obj (Q.obj P))) ≫
      derivedTensorBaseChange.{uR, uRp, max v uA} (algebraMap R R') baseChangeR comparisonR
        (Q.obj K) (Q.obj P) ≫
      baseChangeR.map ((derivedHomAdjunctionOverRing.{uR, max v uR uA uRp,
        max v uR uA uRp + 1} R).tensor.map
        ((𝟙 (Q.obj K), (algebraResolutionIso.{max v uRp} (algebraMap R A) P p).inv) :
          (Q.obj K, Q.obj P) ⟶ (Q.obj K, derivedAlgebraSingle.{uR, uA, max v uRp}
                (algebraMap R A)))) := by
  have hn := derivedTensorBaseChange_naturality.{uR, uRp, max v uA} (algebraMap R R') baseChangeR
    comparisonR (𝟙 (Q.obj K)) (algebraResolutionIso.{max v uRp} (algebraMap R A) P p).inv
  rw [CategoryTheory.Functor.map_id] at hn
  rw [← hn, ← Category.assoc]
  congr 1
  rw [← Functor.map_comp]
  exact congrArg _ (Prod.ext (Category.comp_id _).symm rfl)

omit [Algebra R R'] in
/-- At a K-flat complex `K`, the base change of the inverse of the projection formula over `R`, read
through the resolution `p` of `A`, is the composite of the base changes of the morphisms that define
it on complexes. -/
private theorem baseChangeR_map_resolvedProjectionFormula_inv
    (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ)
    (hK : CochainComplex.KFlat.{uR, max (max v uRp) uR uA} K) [IsIso (alphaf.app K)] :
    baseChangeR.map ((derivedHomAdjunctionOverRing.{uR, max v uR uA uRp,
        max v uR uA uRp + 1} R).tensor.map
        ((𝟙 (Q.obj K), (algebraResolutionIso.{max v uRp} (algebraMap R A) P p).inv) :
          (Q.obj K, Q.obj P) ⟶ (Q.obj K, derivedAlgebraSingle.{uR, uA, max v uRp}
                (algebraMap R A)))) ≫
      baseChangeR.map
          ((resolvedProjectionFormula.{max v uRp} (algebraMap R A) Ff alphaf P hP p).inv.app
        (Q.obj K)) =
    baseChangeR.map (derivedTensorComparison.{uR, max (max v uRp) uR uA} R K P hP).hom ≫
      baseChangeR.map (kFlatTensorResolutionIso.{max v uRp} (algebraMap R A) P p K hK).hom ≫
      baseChangeR.map
          (Q.map (extendRestrictComplexIso.{max v uRp} (algebraMap R A) K).inv) ≫
      baseChangeR.map
          ((ModuleCat.restrictScalars.{max v uR uA uRp}
          (algebraMap R A)).mapDerivedCategoryFactors.inv.app bcA[K]) ≫
      baseChangeR.map
          ((ModuleCat.restrictScalars.{max v uR uA uRp} (algebraMap R A)).mapDerivedCategory.map
        (CategoryTheory.inv (alphaf.app K))) := by
  have hpf : (resolvedProjectionFormula.{max v uRp} (algebraMap R A) Ff alphaf P hP p).app
      (Q.obj K) = resolvedProjectionComponent.{max v uRp} (algebraMap R A) Ff alphaf P hP p K hK :=
    Iso.ext (resolvedProjectionFormula_hom_app.{max v uRp} (algebraMap R A) Ff alphaf P hP p K hK)
  refine (baseChangeR.map_comp _ _).symm.trans ((congrArg baseChangeR.map
    ((congrArg (fun z ↦ _ ≫ z) ((congrArg Iso.inv hpf).trans
      (resolvedProjectionComponent_inv.{max v uRp} (algebraMap R A) Ff alphaf P hP p K hK))).trans
      (Iso.hom_inv_id_assoc ((derivedHomAdjunctionOverRing.{uR, max v uR uA uRp,
        max v uR uA uRp + 1} R).tensor.mapIso (Iso.prod (Iso.refl (Q.obj K))
          (algebraResolutionIso.{max v uRp} (algebraMap R A) P p).symm)) _))).trans ?_)
  simp only [Functor.map_comp]

include hTor hf hA hR hP p in
/-- Suppose that the base change of the derived tensor product at the K-flat complexes `K` and `P`
is given by an isomorphism `e` of complexes. Then its composite at `A` with the inverse of the
projection formula over `R` and the inverse of the derived base change comparison
`RingTheory.TorIndependence.derivedBaseChangeComparison` is the class of a morphism of complexes,
followed by the inverses of the comparisons over `A`. -/
private theorem tensorComparisonResolved_source
    (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ)
    (hK : CochainComplex.KFlat.{uR, max (max v uRp) uR uA} K)
    [IsIso (comparisonR.app K)] [IsIso (comparisonR.app P)] [IsIso (alphaf.app K)]
    [IsIso (comparisonA.app bcA[K])]
    (hFL : CochainComplex.KFlat.{uRp, max v uR uA uRp} bcR'[P])
    (e : tensorComplex.{uRp, max v uR uA uRp} bcR'[K] bcR'[P] ≅
      (ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp} (algebraMap R R')).mapHomologicalComplex
        (ComplexShape.up ℤ) |>.obj (tensorComplex.{uR, max (max v uRp) uR uA} K P))
    (hval : derivedTensorBaseChange.{uR, uRp, max v uA} (algebraMap R R') baseChangeR comparisonR
        (Q.obj K) (Q.obj P) =
      (tens').map ((CategoryTheory.Prod.mkHom (comparisonR.app K) (comparisonR.app P)) :
            (baseChangeR.obj (Q.obj K), baseChangeR.obj (Q.obj P)) ⟶ (Q.obj bcR'[K],
                Q.obj bcR'[P])) ≫
        (derivedTensorComparison.{uRp, max v uR uA uRp} R' bcR'[K] bcR'[P] hFL).hom ≫
          Q.map e.hom ≫
            (DCAG.DerivedHom.BaseChange.tensorKFlatComparisonIso.{uR, uRp, max v uA}
              (algebraMap R R') baseChangeR comparisonR K P hK hP).inv) :
    (derivedTensorComparison.{uRp, max v uR uA uRp} R' bcR'[K] bcR'[P] hFL).inv ≫
      (tens').map ((CategoryTheory.inv (comparisonR.app K), CategoryTheory.inv (comparisonR.app P) ≫
            baseChangeR.map (algebraResolutionIso.{max v uRp} (algebraMap R A) P p).inv) :
          (Q.obj bcR'[K], Q.obj bcR'[P]) ⟶ (baseChangeR.obj (Q.obj K),
            baseChangeR.obj (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A)))) ≫
      derivedTensorBaseChange.{uR, uRp, max v uA} (algebraMap R R') baseChangeR comparisonR
        (Q.obj K) (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A)) ≫
      baseChangeR.map ((resolvedProjectionFormula.{max v uRp} (algebraMap R A) Ff alphaf P
          hP p).inv.app
        (Q.obj K)) ≫
      (restrictionBaseChangeIsoGeneral.{uR, uA, uRp, v} hTor baseChangeR comparisonR hR baseChangeA
        comparisonA hA).inv.app ((Q ⋙ Ff).obj K) =
    Q.map e.hom ≫
      Q.map (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (HomologicalComplex.mapBifunctorMap (𝟙 K) p
              (CochainComplex.Tor.moduleTensorBifunctor.{uR, max (max v uRp) uR uA} R)
            (ComplexShape.up ℤ))) ≫
      Q.map (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (extendRestrictComplexIso.{max v uRp} (algebraMap R A) K).inv) ≫
      Q.map ((NatTrans.mapHomologicalComplex (RingTheory.TorIndependence.derivedBaseChangeComparison
            (algebraMap R A) (algebraMap R R')
            (algebraMap A (TensorProduct R A R')) (algebraMap R' (TensorProduct R A R'))
            ((IsScalarTower.algebraMap_eq R A (TensorProduct R A R')).symm.trans
              (IsScalarTower.algebraMap_eq R R' (TensorProduct R A R')))
            baseChangeR baseChangeA comparisonR comparisonA).1 (ComplexShape.up ℤ)).app bcA[K]) ≫
      CategoryTheory.inv
          ((ModuleCat.restrictScalars.{max v uR uA uRp}
                (algebraMap R' (TensorProduct R A R'))).mapDerivedCategory.map
              (comparisonA.app bcA[K]) ≫
            (ModuleCat.restrictScalars.{max v uR uA uRp}
                (algebraMap R' (TensorProduct R A R'))).mapDerivedCategoryFactors.hom.app
              (((ModuleCat.extendScalars.{uA, max uA uRp, max v uR uA uRp}
                (algebraMap A (TensorProduct R A R'))).mapHomologicalComplex
                  (ComplexShape.up ℤ)).obj bcA[K])) ≫
      (baseChangeA ⋙ (res').mapDerivedCategory).map (CategoryTheory.inv (alphaf.app K)) := by
  have hN : CochainComplex.KFlat.{uA, max v uR uRp} bcA[K] :=
    CochainComplex.KFlat.ScalarBaseChange.kFlat_extendScalars.{uR, uA, max v uRp}
      (algebraMap R A) K hK
  have := CochainComplex.DerivedExtensionScalars.isIso_comparison_app_of_kFlat.{uA, max uA uRp,
    max v uR} (algebraMap A (TensorProduct R A R')) baseChangeA comparisonA _ hN
  have H6 := (restrictionBaseChangeIsoGeneral.{uR, uA, uRp, v} hTor baseChangeR comparisonR hR
    baseChangeA comparisonA hA).inv.naturality (CategoryTheory.inv (alphaf.app K))
  have H7 := restrictionBaseChangeIsoGeneral_inv_app_q_obj.{uR, uA, uRp, v} hTor baseChangeR
    comparisonR baseChangeA comparisonA bcA[K]
  have H9 := comparisonR.naturality (extendRestrictComplexIso.{max v uRp} (algebraMap R A) K).inv
  have H10 := comparisonR.naturality (HomologicalComplex.mapBifunctorMap (𝟙 K) p
    (CochainComplex.Tor.moduleTensorBifunctor.{uR, max (max v uRp) uR uA} R) (ComplexShape.up ℤ))
  have H11 : ((DCAG.DerivedHom.BaseChange.tensorKFlatComparisonIso.{uR, uRp, max v uA}
        (algebraMap R R') baseChangeR comparisonR K P hK hP).inv ≫
      baseChangeR.map (derivedTensorComparison.{uR, max (max v uRp) uR uA} R K P hP).hom) ≫
      comparisonR.app (tensorComplex.{uR, max (max v uRp) uR uA} K P) = 𝟙 _ := by
    rw [Category.assoc]
    exact Iso.inv_hom_id _
  exact tensorComparison_source_half _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (tensor_map_comp_derivedTensorBaseChange.{uR, uA, uRp, v} baseChangeR comparisonR P p K) hval
    (inv_comp_map_prod_comp_hom _ _ _ (IsIso.inv_hom_id _) (IsIso.inv_hom_id _) _)
    (baseChangeR_map_resolvedProjectionFormula_inv.{uR, uA, uRp, v} baseChangeR Ff alphaf P hP p K
      hK) H6 H7 ((baseChangeR.map_comp _ _).symm.trans ((congrArg baseChangeR.map
        (Iso.inv_hom_id_app _ _)).trans (baseChangeR.map_id _))) H9 H10 H11

/-- The two comparisons of `A ⊗_R R' ⊗_R K` with `(A ⊗_R R') ⊗_{R'} (R' ⊗_R K)` are inverse to each
other. -/
private theorem map_extendScalarsCompInvOfEq_comp_inv
    (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) :
    Q.map ((NatTrans.mapHomologicalComplex
    (RingTheory.TorIndependence.extendScalarsCompInvOfEq.{uR, uRp, max uA uRp, max v uA}
      (algebraMap R R') ι'
      (algebraMap R (TensorProduct R A R')) algebraMap_tensorProduct_comp_right)
    (ComplexShape.up ℤ)).app K) ≫
    Q.map ((NatIso.mapHomologicalComplex
        (extendScalarsCompIsoOfEq.{uR, uRp, max uA uRp, max v uA} (algebraMap R R') ι'
          (algebraMap R (TensorProduct R A R')) algebraMap_tensorProduct_comp_right)
              (ComplexShape.up ℤ)).app K).inv =
    𝟙 _ := by
  rw [← extendScalarsCompIsoOfEq_hom.{uR, uRp, max uA uRp, max v uA}]
  exact (Q.map_comp _ _).symm.trans ((congrArg Q.map
    ((NatIso.mapHomologicalComplex (extendScalarsCompIsoOfEq.{uR, uRp, max uA uRp, max v uA}
        (algebraMap R R') ι'
          (algebraMap R (TensorProduct R A R')) algebraMap_tensorProduct_comp_right)
              (ComplexShape.up ℤ)).app K).hom_inv_id).trans
      (Q.map_id _))

omit [QuasiIso p] in
/-- In the derived tensor product over `R'`, the inverse of the resolution of `A ⊗_R R'`, the
inverse of the comparison of `K`, and the morphism given by both have the identity as composite. -/
private theorem tensor_map_algebraResolutionIso_comp
    (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) [IsIso (comparisonR.app K)]
    [QuasiIso p'] :
    (tens').map (((𝟙 (Q.obj bcR'[K]), (algebraResolutionIso.{max v uR} ι' bcR'[P] p').inv) :
        (Q.obj bcR'[K], Q.obj bcR'[P]) ⟶ (Q.obj bcR'[K],
              (derivedAlgebraSingle.{uRp, max uA uRp, max v uR} ι')))) ≫
    (tens').map (((CategoryTheory.inv (comparisonR.app K), 𝟙
          (derivedAlgebraSingle.{uRp, max uA uRp, max v uR} ι')) :
        (Q.obj bcR'[K], (derivedAlgebraSingle.{uRp, max uA uRp, max v uR} ι')) ⟶
          (baseChangeR.obj (Q.obj K), (derivedAlgebraSingle.{uRp, max uA uRp, max v uR} ι')))) ≫
    (tens').map (((comparisonR.app K, (algebraResolutionIso.{max v uR} ι' bcR'[P] p').hom) :
        (baseChangeR.obj (Q.obj K), (derivedAlgebraSingle.{uRp, max uA uRp, max v uR} ι')) ⟶
          (Q.obj bcR'[K], Q.obj bcR'[P]))) = 𝟙 _ := by
  rw [← Functor.map_comp]
  refine map_prod_comp_eq_id _ _ _ ?_ ?_
  · exact (Category.id_comp _).trans (IsIso.inv_hom_id _)
  · exact (congrArg (fun z ↦ _ ≫ z) (Category.id_comp _)).trans (Iso.inv_hom_id _)

/-- The isomorphism of the derived with the termwise restriction of scalars to `R'` is natural for
the isomorphism of the two iterated extensions of scalars of `K`. -/
private theorem map_comp_mapDerivedCategoryFactors_hom_app
    (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) :
    (res').mapDerivedCategory.map (Q.map ((NatTrans.mapHomologicalComplex
        (RingTheory.TorIndependence.extendScalarsCompInvOfEq.{uR, uA, max uA uRp, max v uRp}
          (algebraMap R A) (algebraMap A (TensorProduct R A R'))
              (algebraMap R (TensorProduct R A R'))
          algebraMap_tensorProduct_comp_left) (ComplexShape.up ℤ)).app K)) ≫
              (res').mapDerivedCategory.map (Q.map ((NatIso.mapHomologicalComplex
        (extendScalarsCompIsoOfEq.{uR, uRp, max uA uRp, max v uA} (algebraMap R R') ι'
          (algebraMap R (TensorProduct R A R')) algebraMap_tensorProduct_comp_right)
        (ComplexShape.up ℤ)).app K).inv) ≫
    (res').mapDerivedCategoryFactors.hom.app
        (((ModuleCat.extendScalars.{uRp, max uA uRp, max v uR uA uRp} ι').mapHomologicalComplex
      (ComplexShape.up ℤ)).obj bcR'[K]) =
    (res').mapDerivedCategoryFactors.hom.app
        (((ModuleCat.extendScalars.{uA, max uA uRp, max v uR uA uRp}
      (algebraMap A (TensorProduct R A R'))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          bcA[K]) ≫
    Q.map (((res').mapHomologicalComplex (ComplexShape.up ℤ)).map (((NatTrans.mapHomologicalComplex
        (RingTheory.TorIndependence.extendScalarsCompInvOfEq.{uR, uA, max uA uRp, max v uRp}
          (algebraMap R A) (algebraMap A (TensorProduct R A R'))
              (algebraMap R (TensorProduct R A R'))
          algebraMap_tensorProduct_comp_left) (ComplexShape.up ℤ)).app K) ≫
              ((NatIso.mapHomologicalComplex
        (extendScalarsCompIsoOfEq.{uR, uRp, max uA uRp, max v uA} (algebraMap R R') ι'
          (algebraMap R (TensorProduct R A R')) algebraMap_tensorProduct_comp_right)
        (ComplexShape.up ℤ)).app K).inv)) := by
  rw [← Category.assoc]
  exact (((res').mapDerivedCategory.map_comp _ _).symm.trans (congrArg (res').mapDerivedCategory.map
    (Q.map_comp _ _).symm) =≫ _).trans ((res').mapDerivedCategoryFactors.hom.naturality _)

include hf hA hR hi p in
omit [QuasiIso p] in
/-- The composite of the isomorphism of the four derived extensions of scalars with the projection
formula over `R'`, at a K-flat complex, is the comparison over `A ⊗_R R'`, followed by the class of
a morphism of complexes. -/
private theorem tensorComparisonResolved_target
    (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ)
    (hK : CochainComplex.KFlat.{uR, max (max v uRp) uR uA} K)
    [IsIso (comparisonR.app K)] [IsIso (alphaf.app K)]
    (hL : CochainComplex.KFlat.{uRp, max (max v uR) uRp (max uA uRp)} bcR'[K])
    (hP' : CochainComplex.KFlat.{uRp, max (max v uR) uRp (max uA uRp)} bcR'[P])
    [QuasiIso p'] :
    (baseChangeA ⋙ (res').mapDerivedCategory).map (CategoryTheory.inv (alphaf.app K)) ≫
      (res').mapDerivedCategory.map
          ((derivedBaseChangeSquareIso Ff alphaf baseChangeA comparisonA baseChangeR
        comparisonR Fi alphai).hom.app (Q.obj K)) ≫
      (resolvedProjectionFormula.{max v uR} ι' Fi alphai bcR'[P] hP'
          p').hom.app (baseChangeR.obj (Q.obj K)) ≫
      (tens').map (((comparisonR.app K, (algebraResolutionIso.{max v uR} ι' bcR'[P] p').hom) :
          (baseChangeR.obj (Q.obj K), (derivedAlgebraSingle.{uRp, max uA uRp, max v uR} ι')) ⟶
            (Q.obj bcR'[K], Q.obj bcR'[P]))) ≫
      (derivedTensorComparison.{uRp, max (max v uR) uRp (max uA uRp)} R' bcR'[K] bcR'[P] hP').hom ≫
      (kFlatTensorResolutionIso.{max v uR} ι' bcR'[P] p' bcR'[K] hL).hom =
    (res').mapDerivedCategory.map (comparisonA.app bcA[K]) ≫
      (res').mapDerivedCategoryFactors.hom.app
          (((ModuleCat.extendScalars.{uA, max uA uRp, max v uR uA uRp}
        (algebraMap A (TensorProduct R A R'))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            bcA[K]) ≫
      Q.map (((res').mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((NatTrans.mapHomologicalComplex
          (RingTheory.TorIndependence.extendScalarsCompInvOfEq.{uR, uA, max uA uRp, max v uRp}
            (algebraMap R A) (algebraMap A (TensorProduct R A R'))
                (algebraMap R (TensorProduct R A R'))
            algebraMap_tensorProduct_comp_left) (ComplexShape.up ℤ)).app K) ≫
                ((NatIso.mapHomologicalComplex
          (extendScalarsCompIsoOfEq.{uR, uRp, max uA uRp, max v uA} (algebraMap R R') ι'
            (algebraMap R (TensorProduct R A R')) algebraMap_tensorProduct_comp_right)
          (ComplexShape.up ℤ)).app K).inv)) ≫
      Q.map (extendRestrictComplexIso.{max v uR} ι' bcR'[K]).hom := by
  have hcR := compComparisonOfEq_app_eq_right.{uR, uA, uRp, v} baseChangeR comparisonR Fi alphai
    (algebraMap R (TensorProduct R A R')) algebraMap_tensorProduct_comp_right K
  have hcL := compComparisonOfEq_app_eq_left.{uR, uA, uRp, v} baseChangeA comparisonA Ff alphaf
    (algebraMap R (TensorProduct R A R')) algebraMap_tensorProduct_comp_left K
  have hσc := derivedBaseChangeSquareIso_hom_app_comp_comparison.{uR, uA, uRp, v} Ff alphaf
    baseChangeA comparisonA baseChangeR comparisonR Fi alphai K
  have hcc := isIso_compComparisonOfEq_right_app_of_kFlat.{uR, uA, uRp, v} baseChangeR comparisonR
    Fi alphai K hK
  have hσ := tensorComparison_conj _ _ (by rw [← Functor.map_comp, IsIso.inv_hom_id,
      CategoryTheory.Functor.map_id]) _ _ _ _ _ hσc hcL
  have H14 := ((res').mapDerivedCategory.map_comp _ _).symm.trans
      ((congrArg (res').mapDerivedCategory.map hσ).trans
        (((res').mapDerivedCategory.map_comp _ _).trans
          (congrArg (fun z ↦ _ ≫ z) ((res').mapDerivedCategory.map_comp _ _))))
  have H15 := eq_comp_of_comp_eq _ _ _ _ _ (by rw [← Functor.map_comp, IsIso.hom_inv_id,
      CategoryTheory.Functor.map_id]) ((resolvedProjectionFormula.{max v uR} ι' Fi alphai
          bcR'[P] hP' p').hom.naturality (comparisonR.app K))
  have H16 := (resolvedProjectionFormula_hom_app.{max v uR} ι' Fi alphai
      _ hP' p' _ hL).trans (resolvedProjectionComponent_hom.{max v uR} ι' Fi alphai _ hP' p' _ hL)
  have h17c := inv_comp_comp_eq _ _ _ _ _ (hc := hcc) hcR
    (map_extendScalarsCompInvOfEq_comp_inv.{uR, uA, uRp, v} K)
  have H17 := ((congrArg (fun z ↦ _ ≫ z)
      ((res').mapDerivedCategory.map_comp _ _).symm).trans
    ((res').mapDerivedCategory.map_comp _ _).symm).trans
      (congrArg (res').mapDerivedCategory.map h17c)
  exact tensorComparison_target_half _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H14 H15 H16 H17
    (tensor_map_algebraResolutionIso_comp.{uR, uA, uRp, v} baseChangeR comparisonR baseChangeA
      comparisonA P p K) (Iso.inv_hom_id _) (Iso.inv_hom_id _)
    (map_comp_mapDerivedCategoryFactors_hom_app.{uR, uA, uRp, v} K)

include hTor hA hR in
/-- Read through the same isomorphisms, the isomorphism of the derived base change of `A` with
`A ⊗_R R'` is the class of the morphism that `baseChangeResolution` induces on tensor products. -/
private theorem tensorComparisonResolved_rhs (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ)
    [IsIso (comparisonR.app K)] [IsIso (comparisonR.app P)]
    (hFL : CochainComplex.KFlat.{uRp, max v uR uA uRp} bcR'[P])
    (hL : CochainComplex.KFlat.{uRp, max (max v uR) uRp (max uA uRp)} bcR'[K])
    (hP' : CochainComplex.KFlat.{uRp, max (max v uR) uRp (max uA uRp)} bcR'[P])
    [QuasiIso p'] :
    (derivedTensorComparison.{uRp, max v uR uA uRp} R' bcR'[K] bcR'[P] hFL).inv ≫
      (tens').map ((CategoryTheory.inv (comparisonR.app K),
          CategoryTheory.inv (comparisonR.app P) ≫ baseChangeR.map
              (algebraResolutionIso.{max v uRp} (algebraMap R A) P p).inv) :
          (Q.obj bcR'[K], Q.obj bcR'[P]) ⟶ (baseChangeR.obj (Q.obj K), baseChangeR.obj
              (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A)))) ≫
      (tens').map ((𝟙 (baseChangeR.obj (Q.obj K)),
            (derivedBaseChangeAlgebraIso.{uR, uA, uRp, v} hTor baseChangeR comparisonR hR
            baseChangeA comparisonA hA).hom) :
          (baseChangeR.obj (Q.obj K), baseChangeR.obj
              (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A))) ⟶
            (baseChangeR.obj (Q.obj K), (derivedAlgebraSingle.{uRp, max uA uRp, max v uR} ι'))) ≫
      (tens').map (((comparisonR.app K, (algebraResolutionIso.{max v uR} ι' bcR'[P] p').hom) :
          (baseChangeR.obj (Q.obj K), (derivedAlgebraSingle.{uRp, max uA uRp, max v uR} ι')) ⟶
            (Q.obj bcR'[K], Q.obj bcR'[P]))) ≫
      (derivedTensorComparison.{uRp, max (max v uR) uRp (max uA uRp)} R' bcR'[K] bcR'[P] hP').hom ≫
      (kFlatTensorResolutionIso.{max v uR} ι' bcR'[P] p' bcR'[K] hL).hom =
    (kFlatTensorResolutionIso.{max v uR} ι' bcR'[P] p' bcR'[K] hL).hom := by
  have hc := comparisonR_app_comp_Q_map_baseChangeResolution.{uR, uA, uRp, v} hTor baseChangeR
    comparisonR baseChangeA comparisonA P p
  have hq : IsIso (Q.map p') :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
  refine tensorComparison_rhs _ _ _ _ _ _ ?_ (Iso.inv_hom_id _)
  rw [← Functor.map_comp]
  refine map_prod_comp_eq_id _ _ _ ?_ ?_
  · exact (congrArg (fun z ↦ _ ≫ z) (Category.id_comp _)).trans (IsIso.inv_hom_id _)
  · exact tensorComparison_alg _ _ _ _ _ _ (hq := hq) hc
      (congrArg baseChangeR.map (Category.comp_id (Q.map p))) (Category.id_comp _)

omit hR in
/-- In the derived tensor product over `R'`, the comparisons of `K` and of the resolution `p`,
followed by their inverses, are the identity. -/
private theorem tensor_map_comp_inv
    (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) [IsIso (comparisonR.app K)]
    [IsIso (comparisonR.app P)] :
    (tens').map (((comparisonR.app K, baseChangeR.map
          (algebraResolutionIso.{max v uRp} (algebraMap R A) P p).hom ≫ comparisonR.app P) :
        (baseChangeR.obj (Q.obj K), baseChangeR.obj
            (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A))) ⟶
          (Q.obj bcR'[K], Q.obj bcR'[P]))) ≫
    (tens').map ((CategoryTheory.inv (comparisonR.app K),
        CategoryTheory.inv (comparisonR.app P) ≫ baseChangeR.map
            (algebraResolutionIso.{max v uRp} (algebraMap R A) P p).inv) :
        (Q.obj bcR'[K], Q.obj bcR'[P]) ⟶ (baseChangeR.obj (Q.obj K), baseChangeR.obj
            (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A)))) = 𝟙 _ := by
  refine map_prod_comp_eq_id _ _ _ ?_ ?_
  · exact IsIso.hom_inv_id _
  · exact (Category.assoc _ _ _).trans ((congrArg (fun z ↦ _ ≫ z)
      (IsIso.hom_inv_id_assoc _ _)).trans ((baseChangeR.map_comp _ _).symm.trans
        ((congrArg baseChangeR.map
            (algebraResolutionIso.{max v uRp} (algebraMap R A) P p).hom_inv_id).trans
            (baseChangeR.map_id _))))

omit [QuasiIso p] in
/-- In the derived tensor product over `R'`, the comparison of `K` and the resolution of `A ⊗_R R'`,
followed by their inverses, are the identity. -/
private theorem tensor_map_algebraResolutionIso_comp_inv
    (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) [IsIso (comparisonR.app K)]
    [QuasiIso p'] :
    (tens').map (((comparisonR.app K, (algebraResolutionIso.{max v uR} ι' bcR'[P] p').hom) :
        (baseChangeR.obj (Q.obj K), (derivedAlgebraSingle.{uRp, max uA uRp, max v uR} ι')) ⟶
          (Q.obj bcR'[K], Q.obj bcR'[P]))) ≫
    (tens').map (((CategoryTheory.inv (comparisonR.app K), (algebraResolutionIso.{max v uR} ι'
          bcR'[P] p').inv) :
        (Q.obj bcR'[K], Q.obj bcR'[P]) ⟶ (baseChangeR.obj (Q.obj K),
              (derivedAlgebraSingle.{uRp, max uA uRp, max v uR} ι')))) =
              𝟙 _ := by
  refine map_prod_comp_eq_id _ _ _ ?_ ?_
  · exact IsIso.hom_inv_id _
  · exact (algebraResolutionIso.{max v uR} ι' bcR'[P] p').hom_inv_id

include hTor hf hA hR hi hP p in
/-- The projection formulas given by `P` and its base change are compatible at a K-flat complex `K`
if the base change of the derived tensor product is given by the isomorphism `e` between the base
change of the tensor product of complexes and the tensor product of the base changes. -/
private theorem tensorComparisonCompatibilityOf_resolved_of_isTensorBaseChangeIso
    (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ)
    (hK : CochainComplex.KFlat.{uR, max (max v uRp) uR uA} K)
    (hP' : CochainComplex.KFlat.{uRp, max (max v uR) uRp (max uA uRp)} bcR'[P])
    [QuasiIso p']
    (e : tensorComplex.{uRp, max v uR uA uRp} bcR'[K] bcR'[P] ≅
      (ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp} (algebraMap R R')).mapHomologicalComplex
        (ComplexShape.up ℤ) |>.obj (tensorComplex.{uR, max (max v uRp) uR uA} K P))
    (hval : derivedTensorBaseChange.{uR, uRp, max v uA} (algebraMap R R') baseChangeR comparisonR
        (Q.obj K) (Q.obj P) =
      (tens').map ((CategoryTheory.Prod.mkHom (comparisonR.app K) (comparisonR.app P)) :
            (baseChangeR.obj (Q.obj K), baseChangeR.obj (Q.obj P)) ⟶ (Q.obj bcR'[K],
                Q.obj bcR'[P])) ≫
        (derivedTensorComparison.{uRp, max v uR uA uRp} R' bcR'[K] bcR'[P] hP').hom ≫
          Q.map e.hom ≫
            (DCAG.DerivedHom.BaseChange.tensorKFlatComparisonIso.{uR, uRp, max v uA}
              (algebraMap R R') baseChangeR comparisonR K P hK hP).inv)
    (he : IsTensorBaseChangeIso.{uR, uRp, max v uA} (algebraMap R R') K P e) :
    TensorComparisonCompatibilityOf hTor baseChangeR comparisonR baseChangeA comparisonA
      Ff alphaf Fi alphai
      (resolvedProjectionFormula.{max v uRp} (algebraMap R A) Ff alphaf P hP p)
      (resolvedProjectionFormula.{max v uR} ι' Fi alphai bcR'[P] hP' p') (Q.obj K) := by
  have := CochainComplex.DerivedExtensionScalars.isIso_comparison_app_of_kFlat.{uR, uRp, max v uA}
    (algebraMap R R') baseChangeR comparisonR K hK
  have := CochainComplex.DerivedExtensionScalars.isIso_comparison_app_of_kFlat.{uR, uRp, max v uA}
    (algebraMap R R') baseChangeR comparisonR P hP
  have := CochainComplex.DerivedExtensionScalars.isIso_comparison_app_of_kFlat.{uR, uA, max v uRp}
    (algebraMap R A) Ff alphaf K hK
  have : IsIso
      (comparisonA.app bcA[K]) :=
    CochainComplex.DerivedExtensionScalars.isIso_comparison_app_of_kFlat.{uA, max uA uRp,
      max v uR} (algebraMap A (TensorProduct R A R')) baseChangeA comparisonA _
      (CochainComplex.KFlat.ScalarBaseChange.kFlat_extendScalars.{uR, uA, max v uRp}
        (algebraMap R A) K hK)
  have hL := CochainComplex.KFlat.ScalarBaseChange.kFlat_extendScalars.{uR, uRp, max v uA}
    (algebraMap R R') K hK
  have Hs := tensorComparisonResolved_source.{uR, uA, uRp, v} hTor baseChangeR comparisonR
    baseChangeA comparisonA Ff alphaf P hP p K hK hP' e hval
  have Ht := tensorComparisonResolved_target.{uR, uA, uRp, v} baseChangeR comparisonR
    baseChangeA comparisonA Ff alphaf Fi alphai P p K hK hL hP'
  have Hr := tensorComparisonResolved_rhs.{uR, uA, uRp, v} hTor baseChangeR comparisonR
    baseChangeA comparisonA P p K hP' hL hP'
  have Hf := tensorComparison_full _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hs Ht
    (IsIso.inv_hom_id _)
  have hQ := (map_comp_map_map_comp Q
    ((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp} (algebraMap R R')).mapHomologicalComplex
      (ComplexShape.up ℤ)) _ _ _ _ _ _).trans (congrArg Q.map
    (chainIdentity.{uR, uA, uRp, v} baseChangeR comparisonR baseChangeA comparisonA P p K e he))
  exact comp_eq_of_split_comp_eq _ _ _ _ _ _ _ _ _ _ (Iso.hom_inv_id _)
    (tensor_map_comp_inv.{uR, uA, uRp, v} baseChangeR comparisonR P p K) _ _ _
    (tensor_map_algebraResolutionIso_comp_inv.{uR, uA, uRp, v} baseChangeR comparisonR baseChangeA
      comparisonA P p K) (Iso.hom_inv_id _) (Iso.hom_inv_id _) (Hf.trans (hQ.trans Hr.symm))

include hTor hf hA hR hi hP p in
/-- The projection formulas given by `P` and its base change are compatible at a K-flat complex. -/
private theorem tensorComparisonCompatibilityOf_resolved
    (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ)
    (hK : CochainComplex.KFlat.{uR, max v uA uRp} K)
    (hP' : CochainComplex.KFlat.{uRp, max (max v uR) uRp (max uA uRp)} bcR'[P]) [QuasiIso p'] :
    TensorComparisonCompatibilityOf hTor baseChangeR comparisonR baseChangeA comparisonA
      Ff alphaf Fi alphai
      (resolvedProjectionFormula.{max v uRp} (algebraMap R A) Ff alphaf P hP p)
      (resolvedProjectionFormula.{max v uR} ι' Fi alphai bcR'[P] hP' p') (Q.obj K) := by
  obtain ⟨hFL, e, he, hv⟩ := tensorBaseChangeMor_eq_q_obj.{uR, uRp, max v uA} (algebraMap R R')
    baseChangeR comparisonR (totalDerivedExtensionScalars (algebraMap R R')) K P hK hP
  exact tensorComparisonCompatibilityOf_resolved_of_isTensorBaseChangeIso.{uR, uA, uRp, v} hTor
    baseChangeR comparisonR baseChangeA comparisonA Ff alphaf Fi alphai P hP p K hK hP' e
    ((tensorBaseChangeMor_eq_derivedTensorBaseChange_of_kFlat.{uR, uRp, max v uA} (algebraMap R R')
      baseChangeR comparisonR (totalDerivedExtensionScalars (algebraMap R R')) K P hK hP).symm.trans
      hv) he

include hTor hf hi in
/-- `exists_restrictScalars_map_derivedHomBaseChange_app_eq` for given derived extensions of
scalars. -/
private theorem exists_restrictScalars_map_derivedHomBaseChange_app_eq_of_models
    (K : DerivedCategory (ModuleCat.{max v uR uA uRp} R)) :
    ∃ (sIso : _ ≅ baseChangeR.obj
          ((DCAG.DerivedHom.ScalarTransportedInternalHom.hom R).obj
            (Opposite.op (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A)), K)))
      (tIso : _ ≅ (DCAG.DerivedHom.ScalarTransportedInternalHom.hom R').obj
          (Opposite.op (baseChangeR.obj (derivedAlgebraSingle.{uR, uA, max v uRp}
              (algebraMap R A))), baseChangeR.obj K)),
      (res').mapDerivedCategory.map
          ((derivedHomBaseChange.{uR, uA, uRp, v} hTor baseChangeR comparisonR hR
            baseChangeA comparisonA hA).app K) =
        sIso.hom ≫ DCAG.DerivedHom.ExtensionOfScalars.derivedHomBaseChange.{uR, uRp, max v uA}
            (algebraMap R R') baseChangeR comparisonR
                (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A)) K ≫ tIso.inv := by
  obtain ⟨P, p, hP, -, hp, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{uR, max v uA uRp}
    (algebraComplex.{max v uRp} (algebraMap R A))
  have hP' := CochainComplex.KFlat.ScalarBaseChange.kFlat_extendScalars.{uR, uRp, max v uA}
    (algebraMap R R') P hP
  have := quasiIso_baseChangeResolution.{uR, uA, uRp, v} hTor baseChangeR comparisonR
    baseChangeA comparisonA P p hP
  exact ⟨_, _, restrictScalars_map_derivedHomBaseChange_app_eq_of_pf hTor baseChangeR comparisonR
    baseChangeA comparisonA Ff alphaf Fi alphai
    (resolvedProjectionFormula.{max v uRp} (algebraMap R A) Ff alphaf P hP p)
    (resolvedProjectionFormula.{max v uR} ι' Fi alphai bcR'[P] hP'
      (baseChangeResolution.{uR, uA, uRp, v} baseChangeR comparisonR baseChangeA comparisonA P p))
    (fun L hL ↦ tensorComparisonCompatibilityOf_resolved.{uR, uA, uRp, v} hTor baseChangeR
      comparisonR baseChangeA comparisonA Ff alphaf Fi alphai P hP p L hL hP') K⟩

include hTor in
/-- Restricted to `R'`, the base change morphism `RHom_R(A, K) ⊗ᴸ_A A' ⟶ RHom_{R'}(A', K ⊗ᴸ_R R')`
([Stacks, Tag 0E29]) is the base change morphism
`RHom_R(A, K) ⊗ᴸ_R R' ⟶ RHom_{R'}(A ⊗ᴸ_R R', K ⊗ᴸ_R R')` ([Stacks, Tag 0E1X]), up to isomorphisms of
source and target. In particular one is an isomorphism if and only if the other is. -/
@[stacks 0E2A "the comparison of the two maps"]
theorem exists_restrictScalars_map_derivedHomBaseChange_app_eq
    (K : DerivedCategory (ModuleCat.{max v uR uA uRp} R)) :
    ∃ (sIso : _ ≅ baseChangeR.obj
          ((DCAG.DerivedHom.ScalarTransportedInternalHom.hom R).obj
            (Opposite.op (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A)), K)))
      (tIso : _ ≅ (DCAG.DerivedHom.ScalarTransportedInternalHom.hom R').obj
          (Opposite.op (baseChangeR.obj (derivedAlgebraSingle.{uR, uA, max v uRp}
              (algebraMap R A))), baseChangeR.obj K)),
      (res').mapDerivedCategory.map
          ((derivedHomBaseChange.{uR, uA, uRp, v} hTor baseChangeR comparisonR hR
            baseChangeA comparisonA hA).app K) =
        sIso.hom ≫ DCAG.DerivedHom.ExtensionOfScalars.derivedHomBaseChange.{uR, uRp, max v uA}
            (algebraMap R R') baseChangeR comparisonR
                (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A)) K ≫ tIso.inv :=
  exists_restrictScalars_map_derivedHomBaseChange_app_eq_of_models.{uR, uA, uRp, v} hTor
    baseChangeR comparisonR baseChangeA comparisonA
    (canonicalExtensionModel.{uR, uA, max v uRp} R A).functor
    (canonicalExtensionModel.{uR, uA, max v uRp} R A).comparison
    (canonicalExtensionModelIncludeRight.{uR, uA, uRp, max v uR} R A R').functor
    (canonicalExtensionModelIncludeRight.{uR, uA, uRp, max v uR} R A R').comparison
    (hf := (canonicalExtensionModel.{uR, uA, max v uRp} R A).isLeftDerived)
    (hi := (canonicalExtensionModelIncludeRight.{uR, uA, uRp, max v uR} R A R').isLeftDerived) K

end Dualizing
