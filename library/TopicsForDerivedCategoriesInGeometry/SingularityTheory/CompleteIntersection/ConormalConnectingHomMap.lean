/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DerivedCategories.Functors.TwoStepTriangleExactFunctor
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.ConormalTruncationTriangle
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBaseChangeMapHomology
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBaseChangeSquareMap

/-!
# Functoriality of $\theta_{R/A}$

Let `A → A' → R` be surjections of commutative `k`-algebras.  This file proves the two
functorialities of the morphism $\theta_{R/A} : R \to (I / I^2)[2]$ (`conormalConnectingHom`,
[Lan26l, Lemma 4.4]).

* For the kernels `I` of `A → R` and `J` of `A' → R` and the natural map
  $\pi : I / I^2 \to J / J^2$, one has $\theta_{R/A'} = \pi[2] \circ \theta_{R/A}$ in
  `D(R ⊗[k] R)`.
* For the kernels `I'` of `A → A'` and `I` of `A → R`, the quotient map `q : A' → R` and the
  natural map $\iota : I' / (I')^2 \to I / I^2$, one has
  $\theta_{R/A} \circ q = \iota[2] \circ \theta_{A'/A}$ in `D(A' ⊗[k] A')`.

The second equality holds for every morphism of extensions over a homomorphism `S → R` of
`k`-algebras.

## Main results

* `DCAG.CompleteIntersection.conormalConnectingHom_comp_map`: the first equality.
* `DCAG.CompleteIntersection.conormalConnectingHom_comp_squareMap`: the second equality.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Lemma 4.4.
-/

@[expose] public section

open CategoryTheory Pretriangulated

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

open ModuleCat DerivedCategory

open DerivedCategory.TStructure (t)

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

/-- For homomorphisms `k → S → R`, the morphism of diagonal bimodules in `D(S ⊗[k] S)` is the
homomorphism `S → R` of `S ⊗[k] S`-modules, placed in degree zero. -/
lemma diagonalSquareMap_eq (k S R : Type u) [CommRing k] [CommRing S] [CommRing R] [Algebra k S]
    [Algebra k R] [Algebra S R] [IsScalarTower k S R] :
    diagonalSquareMap k S R = (tensorRestrict k S R).singleToMapSingle
      (diagonalModuleMap (IsScalarTower.toAlgHom k S R)) 0 :=
  rfl

/-! ### Two extensions of the same algebra -/

section Base

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {P P' : Algebra.Extension.{u} k R} (g : P.Hom P')
  [Module.Projective k P.Ring] [Module.Projective k P'.Ring]

/-- The morphism $\tau^{\geq -1} \mathcal T_{R/A} \to \tau^{\geq -1} \mathcal T_{R/A'}$ induced
by a morphism of extensions `A → A'` of `R`. -/
def diagonalBaseChangeTruncGEMap : diagonalBaseChangeTruncGE P ⟶ diagonalBaseChangeTruncGE P' :=
  (t.truncGE (-1)).map (diagonalBaseChangeMap g)

/-- The morphism of truncations induces the identity on $H^0 \cong R$. -/
lemma homologyFunctor_map_diagonalBaseChangeTruncGEMap_zero :
    (homologyFunctor _ 0).map (diagonalBaseChangeTruncGEMap g) ≫
        (truncGEHomologyZeroIso P').hom = (truncGEHomologyZeroIso P).hom := by
  rw [truncGEHomologyZeroIso_hom, truncGEHomologyZeroIso_hom, diagonalBaseChangeTruncGEMap,
    homologyTruncGEIso_inv_naturality_assoc, homologyFunctor_map_diagonalBaseChangeMap_zero]

variable [Module.Projective k R]

/-- The morphism of truncations induces the natural map $I / I^2 \to J / J^2$ on $H^{-1}$. -/
lemma homologyFunctor_map_diagonalBaseChangeTruncGEMap_negOne :
    (homologyFunctor _ (-1)).map (diagonalBaseChangeTruncGEMap g) ≫
        (truncGEHomologyNegOneIso P').hom =
      (truncGEHomologyNegOneIso P).hom ≫
        (restrictScalars.{u, u, u} (Algebra.TensorProduct.lmul' k (S := R)).toRingHom).map
          (ModuleCat.ofHom (Algebra.Extension.Cotangent.map g)) := by
  rw [truncGEHomologyNegOneIso_hom, truncGEHomologyNegOneIso_hom, diagonalBaseChangeTruncGEMap,
    homologyTruncGEIso_inv_naturality_assoc, homologyFunctor_map_diagonalBaseChangeMap_negOne,
    Category.assoc]

omit [Module.Projective k P.Ring] [Module.Projective k P'.Ring] [Module.Projective k R] in
/-- The natural map of conormal bimodules is the image of $I / I^2 \to J / J^2$ in
`D(R ⊗[k] R)`. -/
lemma conormalBimoduleMap_eq :
    conormalBimoduleMap g =
      (diagonalRestrict k R).map (ModuleCat.ofHom (Algebra.Extension.Cotangent.map g)) :=
  rfl

/-- **Lemma 4.4** (`lem:theta_functorial`), part (1): for surjections `A → A' → R` of
`k`-algebras with kernels `I` of `A → R` and `J` of `A' → R` and the natural map
$\pi : I / I^2 \to J / J^2$, one has $\theta_{R/A'} = \pi[2] \circ \theta_{R/A}$ in
`D(R ⊗[k] R)`.

Source statement: "Let $A\to A^\prime\to R$ be surjections of finite type $k$-algebras.  Let $I$
and $J$ respectively be the kernels of $A\to R$ and $A^\prime\to R$.  Set
$\pi\colon I/I^2\to J/J^2$ to be the natural morphism.  Then
$\theta_{R/A^\prime}=\pi[2]\circ\theta_{R/A}$ in $D(R\otimes_k R)$."

Here `k` is a commutative ring, `A`, `A'` and `R` are projective over `k`, which holds over a
field, and `A → A'` is any homomorphism compatible with the surjections to `R`; no finiteness
is assumed. -/
@[paper Lan26l "lem:theta_functorial" "(1)"]
theorem conormalConnectingHom_comp_map :
    conormalConnectingHom P ≫ (conormalBimoduleMap g)⟦(2 : ℤ)⟧' = conormalConnectingHom P' := by
  have h := twoStepConnectingHom_naturality (diagonalBaseChangeTruncGEMap g)
    (truncGEHomologyZeroIso P) (truncGEHomologyNegOneIso P) (truncGEHomologyZeroIso P')
    (truncGEHomologyNegOneIso P') (𝟙 _) _
    ((homologyFunctor_map_diagonalBaseChangeTruncGEMap_zero g).trans (Category.comp_id _).symm)
    (homologyFunctor_map_diagonalBaseChangeTruncGEMap_negOne g)
  rw [CategoryTheory.Functor.map_id, Category.id_comp,
    ← conormalConnectingHom_eq_twoStepConnectingHom,
    ← conormalConnectingHom_eq_twoStepConnectingHom] at h
  rwa [conormalBimoduleMap_eq]

/-- The form of Lemma 4.4, part (1), for extension classes: for a morphism `g` of extensions of `R`
and a linear map `ν` on the conormal module of the target, the class of `ν` is the class of `ν ∘ π`
for the natural map `π` of conormal modules. -/
lemma conormalExtClass_comp_map (ν : P'.Cotangent →ₗ[R] R) :
    conormalExtClass P (ν ∘ₗ Algebra.Extension.Cotangent.map g) = conormalExtClass P' ν := by
  let n : conormalBimodule P' ⟶ diagonal k R := (diagonalRestrict k R).map (ModuleCat.ofHom ν)
  have h₁ : (diagonalRestrict k R).map
      (ModuleCat.ofHom (ν ∘ₗ Algebra.Extension.Cotangent.map g)) = conormalBimoduleMap g ≫ n := by
    rw [conormalBimoduleMap_eq]
    exact (diagonalRestrict k R).map_comp (ModuleCat.ofHom (Algebra.Extension.Cotangent.map g))
      (ModuleCat.ofHom ν)
  have h₂ : conormalConnectingHom P ≫ (conormalBimoduleMap g ≫ n)⟦(2 : ℤ)⟧' =
      conormalConnectingHom P' ≫ n⟦(2 : ℤ)⟧' := by
    rw [Functor.map_comp, ← conormalConnectingHom_comp_map g, Category.assoc]
  refine Abelian.Ext.ext ?_
  rw [conormalExtClass_hom, conormalExtClass_hom, h₁]
  exact h₂

end Base

/-! ### Extensions of two algebras -/

section Target

variable {k S R : Type u} [CommRing k] [CommRing S] [CommRing R] [Algebra k S] [Algebra k R]
  [Algebra S R] [IsScalarTower k S R]
  {P : Algebra.Extension.{u} k S} {P' : Algebra.Extension.{u} k R} (g : P.Hom P')
  [Module.Projective k P.Ring] [Module.Projective k P'.Ring]

/-- The morphism $\tau^{\geq -1} \mathcal T_{S/A} \to \tau^{\geq -1} \mathcal T_{R/A'}$ of
`D(S ⊗[k] S)` induced by a morphism of extensions over `S → R`: restriction of scalars is
t-exact, so the target is in degrees `≥ -1`. -/
def diagonalBaseChangeTruncGESquareMap :
    diagonalBaseChangeTruncGE P ⟶
      (tensorRestrict k S R).mapDerivedCategory.obj (diagonalBaseChangeTruncGE P') :=
  t.descTruncGE (diagonalBaseChangeSquareMap g ≫
    (tensorRestrict k S R).mapDerivedCategory.map
      ((t.truncGEπ (-1)).app (diagonalBaseChange P'))) (-1)

/-- For a morphism of presentations from `A → S` to `A' → R`, with `A` and `A'` projective over `k`,
the projection of `S ⊗ᴸ_A S` to its truncation in degrees at least `-1` is compatible with the
morphisms to `R ⊗ᴸ_{A'} R` and to the truncation of the latter. -/
lemma truncGEπ_comp_diagonalBaseChangeTruncGESquareMap :
    (t.truncGEπ (-1)).app (diagonalBaseChange P) ≫ diagonalBaseChangeTruncGESquareMap g =
      diagonalBaseChangeSquareMap g ≫ (tensorRestrict k S R).mapDerivedCategory.map
        ((t.truncGEπ (-1)).app (diagonalBaseChange P')) :=
  t.π_descTruncGE _ _

/-- The diagram chase in the proof of `homologyFunctor_map_diagonalBaseChangeTruncGESquareMap`. -/
private lemma truncGESquareMap_diagram {𝒟 : Type*} [Category* 𝒟] {A B C D E G T : 𝒟} (p : A ⟶ B)
    [IsIso p] (m : B ⟶ C) (y : C ⟶ D) (z : D ⟶ T) (s : A ⟶ E) (f : E ⟶ C) (y' : E ⟶ G) (f' : G ⟶ D)
    (r : B ⟶ T) (e₁ : p ≫ m = s ≫ f) (e₂ : f ≫ y = y' ≫ f') (e₃ : s ≫ y' ≫ f' ≫ z = p ≫ r) :
    m ≫ y ≫ z = r := by
  rw [← cancel_epi p, reassoc_of% e₁, reassoc_of% e₂, e₃]

/-- The effect on `Hⁱ`, for `i ≥ -1`, of the morphism of truncations is that of
$\mathcal T_{S/A} \to \mathcal T_{R/A'}$. -/
lemma homologyFunctor_map_diagonalBaseChangeTruncGESquareMap (i : ℤ) (hi : -1 ≤ i)
    {M : ModuleCat.{u} (S ⊗[k] S)} {N : ModuleCat.{u} (R ⊗[k] R)}
    (φ : (homologyFunctor _ i).obj (diagonalBaseChangeTruncGE P) ⟶ M)
    (ψ : (homologyFunctor _ i).obj (diagonalBaseChangeTruncGE P') ⟶ N)
    (c : M ⟶ (tensorRestrict k S R).obj N)
    (h : (homologyFunctor _ i).map (diagonalBaseChangeSquareMap g) ≫
        ((tensorRestrict k S R).mapDerivedCategoryHomologyIso i).hom.app _ ≫
          (tensorRestrict k S R).map ((homologyFunctor _ i).map
            ((t.truncGEπ (-1)).app (diagonalBaseChange P')) ≫ ψ) =
      ((homologyFunctor _ i).map ((t.truncGEπ (-1)).app (diagonalBaseChange P)) ≫ φ) ≫ c) :
    (homologyFunctor _ i).map (diagonalBaseChangeTruncGESquareMap g) ≫
        ((tensorRestrict k S R).mapDerivedCategoryHomologyIso i).hom.app _ ≫
          (tensorRestrict k S R).map ψ = φ ≫ c := by
  let F := tensorRestrict k S R
  let π : diagonalBaseChange P ⟶ diagonalBaseChangeTruncGE P := (t.truncGEπ (-1)).app _
  let π' : diagonalBaseChange P' ⟶ diagonalBaseChangeTruncGE P' := (t.truncGEπ (-1)).app _
  have : IsIso ((homologyFunctor _ i).map π) :=
    DerivedCategory.isIso_homologyMap_truncGEπ_app (-1) i hi (diagonalBaseChange P)
  have e₁ : (homologyFunctor _ i).map π ≫
      (homologyFunctor _ i).map (diagonalBaseChangeTruncGESquareMap g) =
      (homologyFunctor _ i).map (diagonalBaseChangeSquareMap g) ≫
        (homologyFunctor _ i).map (F.mapDerivedCategory.map π') :=
    (Functor.map_comp _ _ _).symm.trans
      ((congrArg _ (truncGEπ_comp_diagonalBaseChangeTruncGESquareMap g)).trans
        (Functor.map_comp _ _ _))
  have nat := (F.mapDerivedCategoryHomologyIso i).hom.naturality π'
  exact truncGESquareMap_diagram ((homologyFunctor _ i).map π) _ _ _ _ _ _ _ _ e₁ nat
    ((congrArg (fun w ↦ _ ≫ _ ≫ w) (F.map_comp _ _).symm).trans (h.trans (Category.assoc _ _ _)))

variable [Module.Projective k S] [Module.Projective k R]

omit [Module.Projective k P.Ring] [Module.Projective k P'.Ring]
  [Module.Projective k S] [Module.Projective k R] in
/-- The natural map $I' / (I')^2 \to I / I^2$ of diagonal bimodules is that of modules, placed in
degree zero. -/
lemma conormalBimoduleSquareMap_eq :
    conormalBimoduleSquareMap g =
      (tensorRestrict k S R).singleToMapSingle (conormalSquareMap g) 0 :=
  rfl

/-- **Lemma 4.4** (`lem:theta_functorial`), part (2): for surjections `A → A' → R` of
`k`-algebras with kernels `I'` of `A → A'` and `I` of `A → R`, the quotient map `q : A' → R` and
the natural map $\iota : I' / (I')^2 \to I / I^2$, one has
$\theta_{R/A} \circ q = \iota[2] \circ \theta_{A'/A}$ in `D(A' ⊗[k] A')`.

Source statement: "Let $A\to A^\prime\to R$ be surjections of finite type $k$-algebras.  […]  Let
$I^\prime$ and $I$ respectively be the kernels of $A\to A^\prime$ and $A\to R$.  Write
$q\colon A^\prime\to R$ for the quotient morphism and
$\iota\colon I^\prime/(I^\prime)^2\to I/I^2$ for the natural morphism.  Then
$\theta_{R/A}\circ q=\iota[2]\circ\theta_{A^\prime/A}$ in $D(A^\prime\otimes_k A^\prime)$
(here $\mathcal{T}_{R/A}$ is regarded as an $A^\prime$-bimodule by restriction of scalars)."

Here `S` is the source's $A'$; the two surjections onto `S` and `R` may have different sources
`P.Ring` and `P'.Ring`, related by the morphism of extensions `g` over any homomorphism `S → R`,
and the source's statement is the case where `g` is the identity of `A`.  The isomorphism
`commShiftIso` identifies the restriction of a shift with the shift of the restriction.  `k` is a
commutative ring and the algebras are projective over `k`, which holds over a field; no
finiteness is assumed. -/
@[paper Lan26l "lem:theta_functorial" "(2)"]
theorem conormalConnectingHom_comp_squareMap :
    conormalConnectingHom P ≫ (conormalBimoduleSquareMap g)⟦(2 : ℤ)⟧' =
      diagonalSquareMap k S R ≫
        (tensorRestrict k S R).mapDerivedCategory.map (conormalConnectingHom P') ≫
          ((tensorRestrict k S R).mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ := by
  rw [conormalConnectingHom_eq_twoStepConnectingHom, conormalConnectingHom_eq_twoStepConnectingHom,
    conormalBimoduleSquareMap_eq]
  exact (tensorRestrict k S R).twoStepConnectingHom_naturality
    (truncGEHomologyZeroIso P) (truncGEHomologyNegOneIso P) (truncGEHomologyZeroIso P')
    (truncGEHomologyNegOneIso P') (diagonalBaseChangeTruncGESquareMap g) _ _
    (homologyFunctor_map_diagonalBaseChangeTruncGESquareMap g 0 (by lia) _ _ _
      (by rw [map_truncGEπ_comp_truncGEHomologyZeroIso_hom,
            map_truncGEπ_comp_truncGEHomologyZeroIso_hom,
            homologyFunctor_map_diagonalBaseChangeSquareMap_zero]))
    (homologyFunctor_map_diagonalBaseChangeTruncGESquareMap g (-1) le_rfl _ _ _
      (by rw [map_truncGEπ_comp_truncGEHomologyNegOneIso_hom,
            map_truncGEπ_comp_truncGEHomologyNegOneIso_hom,
            homologyFunctor_map_diagonalBaseChangeSquareMap_negOne]))

end Target

end DCAG.CompleteIntersection
