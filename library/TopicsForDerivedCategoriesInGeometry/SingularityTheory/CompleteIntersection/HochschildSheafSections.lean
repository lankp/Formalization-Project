/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.Module.EquivOfSMul
public import Preliminaries.DerivedCategories.ExtOfIso
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.ConormalConnectingHomMap
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalExtAction
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.HochschildSheaf
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.StructureSheafChart

/-!
# Sections of the second Hochschild cohomology sheaf

Let $f \colon X \to \operatorname{Spec}(k)$ be separated and locally of finite type over a
Noetherian ring $k$, and $\mathcal{V}$ the module on $X$ with $R\Delta_*\mathcal{V} \cong
\mathcal{E}xt^2(R\Delta_*\mathcal{O}_X, R\Delta_*\mathcal{O}_X)$.  For every affine open subset $U =
\operatorname{Spec}(R)$ of $X$ there is an isomorphism of $R$-modules $$\Gamma(U, \mathcal{V}) \cong
\operatorname{Ext}^2_{R \otimes_k R}(R, R),$$ compatible with the restriction to smaller affine open
subsets.  This is the second claim of [Lan26l, Lemma 5.2] (`lem:global_hoch`), with display (5.1).

## Main definitions

* `DCAG.CompleteIntersection.diagonalChart`: the open subscheme
  $U \times_k U = \operatorname{Spec}(R \otimes_k R)$ of $X \times_k X$.
* `DCAG.CompleteIntersection.derivedSectionsDiagonalIso`: on it,
  $R\Delta_*\mathcal{O}_X$ is the diagonal bimodule.
* `DCAG.CompleteIntersection.sectionsHochschildSheafEquiv`: the isomorphism (5.1).

## Main results

* `DCAG.CompleteIntersection.sectionsHochschildSheafEquiv_restrict`: its compatibility
  with restriction.

## References

* [Lan26l], Lemma 5.2 (`lem:global_hoch`)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TensorProduct

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace DCAG.CompleteIntersection

section Chart

open ModuleCat.Algebra

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) (j : Spec (.of R) ⟶ X)
  (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R)))

/-- For a scheme $f \colon X \to \operatorname{Spec}(k)$ and $U = \operatorname{Spec}(R)$ open in
$X$, the morphism $\operatorname{Spec}(R \otimes_k R) \cong U \times_k U \to X \times_k X$. -/
def diagonalChart : Spec (.of (R ⊗[k] R)) ⟶ pullback f f :=
  (pullbackSpecIso k R R).inv ≫ pullback.map _ _ f f j j (𝟙 _)
    ((Category.comp_id _).trans hj.symm) ((Category.comp_id _).trans hj.symm)

/-- $U \times_k U$ is open in $X \times_k X$. -/
instance instIsOpenImmersionDiagonalChart [IsOpenImmersion j] :
    IsOpenImmersion (diagonalChart f j hj) := by
  unfold diagonalChart; infer_instance

/-- The first projection on $U \times_k U$. -/
@[reassoc (attr := simp)]
lemma diagonalChart_fst : diagonalChart f j hj ≫ pullback.fst f f =
    Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ j := by
  simp [diagonalChart]

/-- The second projection on $U \times_k U$. -/
@[reassoc (attr := simp)]
lemma diagonalChart_snd : diagonalChart f j hj ≫ pullback.snd f f =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := k) (A := R)
      (B := R)).toRingHom) ≫ j := by
  simp [diagonalChart]

/-- The preimage of $U \times_k U$ under the diagonal of $X$ is $U$, and the diagonal of $U$ is
given by the multiplication $R \otimes_k R \to R$. -/
lemma isPullback_diagonalChart [IsOpenImmersion j] : IsPullback j
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lmul' k (S := R)).toRingHom))
    (pullback.diagonal f) (diagonalChart f j hj) := by
  have h₁ : Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lmul' k (S := R)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]; congr 1; ext r; simp
  have h₂ : Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lmul' k (S := R)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := k) (A := R)
      (B := R)).toRingHom) = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]; congr 1; ext r; simp
  have w : j ≫ pullback.diagonal f =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lmul' k (S := R)).toRingHom) ≫
        diagonalChart f j hj := pullback.hom_ext
    (by rw [Category.assoc, Category.assoc, pullback.diagonal_fst, diagonalChart_fst,
      reassoc_of% h₁, Category.comp_id])
    (by rw [Category.assoc, Category.assoc, pullback.diagonal_snd, diagonalChart_snd,
      reassoc_of% h₂, Category.comp_id])
  have hc (c : PullbackCone (pullback.diagonal f) (diagonalChart f j hj)) :
      (c.snd ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)) ≫ j =
        c.fst := by
    have := c.condition =≫ pullback.fst f f
    rw [Category.assoc, Category.assoc, pullback.diagonal_fst, diagonalChart_fst,
      Category.comp_id] at this
    rw [Category.assoc, this]
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk _
    (fun c ↦ c.snd ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom))
    hc (fun c ↦ ?_) fun c m hm _ ↦ ?_⟩⟩
  · rw [← cancel_mono (diagonalChart f j hj), Category.assoc, ← w,
      ← Category.assoc, hc, c.condition]
  · rw [← cancel_mono j, hm, hc]

variable [IsNoetherianRing k] [LocallyOfFiniteType f] [IsSeparated f] [IsOpenImmersion j]

/-- The sections over $U \times_k U$ of $\mathcal{E}xt^2(R\Delta_*\mathcal{O}_X,
R\Delta_*\mathcal{O}_X) \cong \Delta_*\mathcal{V}$ are the sections of $\mathcal{V}$ over $U$. -/
def sheafExtSectionsEquivHochschildSheaf :
    (sectionsChart (diagonalChart f j hj)).obj (DCAG.SheafOfModules.derivedSheafExt
        (pullback f f).sheaf (derivedPushforwardStructureSheaf (pullback.diagonal f))
        (derivedPushforwardStructureSheaf (pullback.diagonal f)) 2) ≃+
      (sectionsChart j).obj (hochschildSheaf f) :=
  ((sectionsChart (diagonalChart f j hj)).mapIso
    (derivedSheafExtIsoPushforwardHochschildSheaf f)).toLinearEquiv.toAddEquiv.trans
      (sectionsChartPushforwardEquiv (isPullback_diagonalChart f j hj) _)

/-- The isomorphism `sheafExtSectionsEquivHochschildSheaf` is linear along $R \otimes_k R \to R$. -/
lemma sheafExtSectionsEquivHochschildSheaf_smul (t : R ⊗[k] R) (x) :
    sheafExtSectionsEquivHochschildSheaf f j hj (t • x) =
      (Algebra.TensorProduct.lmul' k (S := R) t) • sheafExtSectionsEquivHochschildSheaf f j hj x :=
  (congrArg _ (map_smul ((sectionsChart (diagonalChart f j hj)).mapIso
    (derivedSheafExtIsoPushforwardHochschildSheaf f)).toLinearEquiv t x)).trans
    (sectionsChartPushforwardEquiv_smul (isPullback_diagonalChart f j hj) _ _ _)

/-- The restriction of $R\Delta_*\mathcal{O}_X$ to $U \times_k U = \operatorname{Spec}(R \otimes_k
R)$ is the diagonal bimodule $R$: its derived sections are $R$ in degree zero. -/
def derivedSectionsDiagonalIso :
    (derivedSectionsChart (diagonalChart f j hj)).obj
      (derivedPushforwardStructureSheaf (pullback.diagonal f)) ≅ diagonal k R :=
  derivedSectionsChartStructureSheafIso (pullback.diagonal f) (diagonalChart f j hj)
    _ j (isPullback_diagonalChart f j hj)

/-- The sections over $U \times_k U$ of $\mathcal{E}xt^2(R\Delta_*\mathcal{O}_X,
R\Delta_*\mathcal{O}_X)$ are $\operatorname{Ext}^2_{R \otimes_k R}(R, R)$, by (2.3). -/
def sheafExtSectionsLinearEquivExt :
    (sectionsChart (diagonalChart f j hj)).obj (DCAG.SheafOfModules.derivedSheafExt
        (pullback f f).sheaf (derivedPushforwardStructureSheaf (pullback.diagonal f))
        (derivedPushforwardStructureSheaf (pullback.diagonal f)) 2) ≃ₗ[R ⊗[k] R]
      Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2 :=
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f f ≫ f)
  have hD := derivedCategoryBBounded_isCoherent_derivedPushforwardStructureSheaf
    (pullback.diagonal f)
  Abelian.Ext.linearEquivOfIso (derivedSectionsDiagonalIso f j hj)
    (derivedSectionsDiagonalIso f j hj)
    (globalSectionsDerivedSheafExtLinearEquiv _ _ hD hD _ (diagonalChart f j hj) 2)

/-- **Lemma 5.2** (`lem:global_hoch`), second claim, the isomorphism (5.1) (`eq:local_hoch`).  Let
$f \colon X \to \operatorname{Spec}(k)$ be separated and locally of finite type over a Noetherian
ring $k$, and $U = \operatorname{Spec}(R)$ an affine open subset of $X$.  This is the isomorphism of
$R$-modules $\Gamma(U, \mathcal{V}) \cong \operatorname{Ext}^2_{R \otimes_k R}(R, R)$, for the
module $\mathcal{V}$ of `hochschildSheaf`: both sides are the sections of
$\mathcal{E}xt^2(R\Delta_*\mathcal{O}_X, R\Delta_*\mathcal{O}_X)$ over $U \times_k U$.

Source statement: Let $X$ be a proper $k$-scheme. Denote by $\Delta\colon X\to X\times_k X$ the
diagonal. [...] For every affine open $U=\operatorname{Spec}(R)$ of $X$, there exists an isomorphism
$\Gamma(U,\mathcal{V})\cong\operatorname{Ext}_{R\otimes_k R}^2(R,R)$ which is compatible with
restriction to principal open subsets.

The printed statement is the case of a proper scheme over a field $k$.  The compatibility with
restriction is `sectionsHochschildSheafEquiv_restrict`. -/
@[paper Lan26l "lem:global_hoch" "(second claim, isomorphism)"]
def sectionsHochschildSheafEquiv :
    (sectionsChart j).obj (hochschildSheaf f) ≃ₗ[R]
      Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2 :=
  LinearEquiv.ofSMulComm (sheafExtSectionsEquivHochschildSheaf f j hj)
    (sheafExtSectionsLinearEquivExt f j hj) (algebraMap R (R ⊗[k] R)) (fun r y ↦
      (sheafExtSectionsEquivHochschildSheaf_smul f j hj _ y).trans (congrArg (· • _) (by
        simp [Algebra.TensorProduct.algebraMap_apply]))) algebraMap_smul_ext

/-- The class of a section of $\mathcal{E}xt^2(R\Delta_*\mathcal{O}_X, R\Delta_*\mathcal{O}_X)$ over
$U \times_k U$, as a morphism $R \to R[2]$ of $D(R \otimes_k R)$. -/
theorem sheafExtSectionsLinearEquivExt_hom (σ) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f f ≫ f)
    (sheafExtSectionsLinearEquivExt f j hj σ).hom = (derivedSectionsDiagonalIso f j hj).inv ≫
      globalSectionsDerivedSheafExtLinearEquiv _ _
        (derivedCategoryBBounded_isCoherent_derivedPushforwardStructureSheaf (pullback.diagonal f))
        (derivedCategoryBBounded_isCoherent_derivedPushforwardStructureSheaf (pullback.diagonal f))
        (.of (R ⊗[k] R)) (diagonalChart f j hj) 2 σ ≫
          (derivedSectionsDiagonalIso f j hj).hom⟦(2 : ℤ)⟧' := by
  unfold sheafExtSectionsLinearEquivExt
  exact Abelian.Ext.linearEquivOfIso_hom _ _ _ _

/-- The isomorphism (5.1) on the section of $\mathcal{V}$ given by a section of
$\mathcal{E}xt^2(R\Delta_*\mathcal{O}_X, R\Delta_*\mathcal{O}_X)$ over $U \times_k U$. -/
theorem sectionsHochschildSheafEquiv_apply (σ) :
    sectionsHochschildSheafEquiv f j hj (sheafExtSectionsEquivHochschildSheaf f j hj σ) =
      sheafExtSectionsLinearEquivExt f j hj σ := by
  rw [sectionsHochschildSheafEquiv, LinearEquiv.ofSMulComm_apply]

end Chart

/-! ### Restriction to a smaller affine open subset -/

section Restrict

variable {k R R' : Type u} [CommRing k] [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']
  [Algebra R R'] [IsScalarTower k R R'] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) (j : Spec (.of R) ⟶ X)
  (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R))) (j' : Spec (.of R') ⟶ X)
  (hj' : j' ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R')))
  (ha : Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ j = j')

include ha in
/-- For affine open subsets $U' = \operatorname{Spec}(R') \subseteq U = \operatorname{Spec}(R)$ of
$X$, the inclusion $U' \times_k U' \subseteq U \times_k U$ is given by $R \otimes_k R \to R'
\otimes_k R'$. -/
lemma specMap_comp_diagonalChart :
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R R')
      (IsScalarTower.toAlgHom k R R')).toRingHom) ≫ diagonalChart f j hj =
      diagonalChart f j' hj' := by
  subst ha
  apply pullback.hom_ext
  · rw [Category.assoc, diagonalChart_fst, diagonalChart_fst, ← Spec.map_comp_assoc,
      ← Spec.map_comp_assoc]
    congr 2
    ext r
    simp
  · rw [Category.assoc, diagonalChart_snd, diagonalChart_snd, ← Spec.map_comp_assoc,
      ← Spec.map_comp_assoc]
    congr 2
    ext r
    simp

/-- The diagram chase in the proof of `sectionsHochschildSheafEquiv_restrict`. -/
private lemma ext_square_diagram {D D' : Type*} [Category D] [Category D'] [HasShift D ℤ]
    [HasShift D' ℤ] (F : D' ⥤ D) [F.CommShift ℤ] (q : ℤ) {A A₀ : D} {B B₀ : D'} (e : A ≅ A₀)
    (e' : B ≅ B₀) {s : A₀ ⟶ F.obj B₀} {θ : A ⟶ F.obj B} (hs : e.hom ≫ s = θ ≫ F.map e'.hom)
    {x : A ⟶ A⟦q⟧} {y : B ⟶ B⟦q⟧}
    (h : θ ≫ F.map y ≫ (F.commShiftIso q).hom.app _ = x ≫ θ⟦q⟧') :
    (e.inv ≫ x ≫ e.hom⟦q⟧') ≫ s⟦q⟧' =
      s ≫ F.map (e'.inv ≫ y ≫ e'.hom⟦q⟧') ≫ (F.commShiftIso q).hom.app _ := by
  have h₁ := (F.commShiftIso q).hom.naturality e'.hom
  have h₂ : s = e.inv ≫ θ ≫ F.map e'.hom := by rw [← hs, Iso.inv_hom_id_assoc]
  have h₃ : F.map e'.hom ≫ F.map e'.inv = 𝟙 _ := by rw [← F.map_comp, Iso.hom_inv_id, F.map_id]
  simp only [Functor.comp_map] at h₁
  simp only [Category.assoc, F.map_comp]
  rw [← Functor.map_comp, hs, Functor.map_comp, ← reassoc_of% h, h₁]
  nth_rw 1 [h₂]
  simp only [Category.assoc]
  rw [reassoc_of% h₃]

variable [IsOpenImmersion j] [IsOpenImmersion j']

/-- The isomorphisms of $R\Delta_*\mathcal{O}_X$ on $U \times_k U$ and on $U' \times_k U'$ with the
diagonal bimodules $R$ and $R'$ identify the restriction with the map $R \to R'$. -/
theorem derivedSectionsDiagonalIso_hom_comp_diagonalSquareMap [IsSeparated f] :
    (derivedSectionsDiagonalIso f j hj).hom ≫ diagonalSquareMap k R R' =
      derivedSectionsChartRestrict (diagonalChart f j hj) (diagonalChart f j' hj')
          (CommRingCat.ofHom (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R R')
            (IsScalarTower.toAlgHom k R R')).toRingHom)
          (specMap_comp_diagonalChart f j hj j' hj' ha) _ ≫
        (tensorRestrict k R R').mapDerivedCategory.map (derivedSectionsDiagonalIso f j' hj').hom :=
  derivedSectionsChartStructureSheafIso_hom_comp_singleToMapSingle (pullback.diagonal f)
    (diagonalChart f j hj) _ j (isPullback_diagonalChart f j hj) (diagonalChart f j' hj') _ j'
    (isPullback_diagonalChart f j' hj')
    (CommRingCat.ofHom (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R R')
      (IsScalarTower.toAlgHom k R R')).toRingHom) (CommRingCat.ofHom (algebraMap R R'))
    (specMap_comp_diagonalChart f j hj j' hj' ha) ha
    (CommRingCat.hom_ext (RingHom.ext fun x ↦
      (Algebra.TensorProduct.lmul'_map (IsScalarTower.toAlgHom k R R') x).symm))

variable [IsNoetherianRing k] [LocallyOfFiniteType f] [IsSeparated f]

/-- The isomorphism `sheafExtSectionsEquivHochschildSheaf` is compatible with restriction from $U$
to $U'$. -/
theorem sectionsChartRestrict_sheafExtSectionsEquivHochschildSheaf (σ) :
    sectionsChartRestrict j j' (CommRingCat.ofHom (algebraMap R R')) ha (hochschildSheaf f)
        (sheafExtSectionsEquivHochschildSheaf f j hj σ) =
      sheafExtSectionsEquivHochschildSheaf f j' hj'
        (sectionsChartRestrict (diagonalChart f j hj) (diagonalChart f j' hj')
          (CommRingCat.ofHom (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R R')
            (IsScalarTower.toAlgHom k R R')).toRingHom)
          (specMap_comp_diagonalChart f j hj j' hj' ha) _ σ) := by
  refine Eq.trans ?_ (congrArg (sectionsChartPushforwardEquiv (isPullback_diagonalChart f j' hj') _)
    (sectionsChartRestrict_naturality _ _ _ (specMap_comp_diagonalChart f j hj j' hj' ha)
      (derivedSheafExtIsoPushforwardHochschildSheaf f).hom σ))
  exact sectionsChartRestrict_sectionsChartPushforwardEquiv (isPullback_diagonalChart f j hj)
    (isPullback_diagonalChart f j' hj') _ _ _ ha _ _

/-- **Lemma 5.2** (`lem:global_hoch`), second claim, the compatibility of (5.1) (`eq:local_hoch`)
with restriction.  Let $U' = \operatorname{Spec}(R') \subseteq U = \operatorname{Spec}(R)$ be affine
open subsets of $X$, for example $R' = R_s$ for $s \in R$.  Let $v \in \Gamma(U, \mathcal{V})$, let
$\xi \colon R \to R[2]$ in $D(R \otimes_k R)$ correspond to $v$ and $\xi' \colon R' \to R'[2]$ in
$D(R' \otimes_k R')$ to $v|_{U'}$ under (5.1).  Then $\xi$ and $\xi'$ commute with the map $R \to
R'$: under extension of scalars along $R \otimes_k R \to R' \otimes_k R'$, the class $\xi$ becomes
$\xi'$.

Source statement: Let $X$ be a proper $k$-scheme. Denote by $\Delta\colon X\to X\times_k X$ the
diagonal. [...] For every affine open $U=\operatorname{Spec}(R)$ of $X$, there exists an isomorphism
$\Gamma(U,\mathcal{V})\cong\operatorname{Ext}_{R\otimes_k R}^2(R,R)$ which is compatible with
restriction to principal open subsets.

The isomorphism is `sectionsHochschildSheafEquiv`. -/
@[paper Lan26l "lem:global_hoch" "(second claim, restriction)"]
theorem sectionsHochschildSheafEquiv_restrict (v : (sectionsChart j).obj (hochschildSheaf f)) :
    (sectionsHochschildSheafEquiv f j hj v).hom ≫ (diagonalSquareMap k R R')⟦(2 : ℤ)⟧' =
      diagonalSquareMap k R R' ≫ (tensorRestrict k R R').mapDerivedCategory.map
          (sectionsHochschildSheafEquiv f j' hj'
            (sectionsChartRestrict j j' (CommRingCat.ofHom (algebraMap R R')) ha _ v)).hom ≫
        ((tensorRestrict k R R').mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ := by
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f f ≫ f)
  obtain ⟨σ, rfl⟩ := (sheafExtSectionsEquivHochschildSheaf f j hj).surjective v
  rw [sectionsChartRestrict_sheafExtSectionsEquivHochschildSheaf f j hj j' hj' ha,
    sectionsHochschildSheafEquiv_apply, sectionsHochschildSheafEquiv_apply,
    sheafExtSectionsLinearEquivExt_hom, sheafExtSectionsLinearEquivExt_hom]
  exact ext_square_diagram (tensorRestrict k R R').mapDerivedCategory 2
    (derivedSectionsDiagonalIso f j hj) (derivedSectionsDiagonalIso f j' hj')
    (derivedSectionsDiagonalIso_hom_comp_diagonalSquareMap f j hj j' hj' ha)
    (derivedSectionsChartRestrict_comp_map_sheafExt _ _ _
      (specMap_comp_diagonalChart f j hj j' hj' ha) _ _ _ _ 2 σ)

end Restrict

end DCAG.CompleteIntersection
