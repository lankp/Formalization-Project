/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedSectionDescent
public import Preliminaries.Tags.Attribute
public import SchemeTheory.ToricSchemes.BaseChange
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.Basic

/-!
# Descent of graphs along an extension of the base field

Let $k'$ be an extension of a field $k$, $Z$ and $Y$ schemes over $k$ with $Y$ quasi-compact and
separated, and $E$ in $D^b_{\mathrm{coh}}(Z \times_k Y)$. If the pullback of $E$ to
$(Z \times_k Y) \times_k \operatorname{Spec}(k')$ is the direct image of a shifted invertible sheaf
along the graph of a morphism over $k'$, then this morphism is the base change of a morphism
$g \colon Z \to Y$ over $k$, and $E$ is the direct image of a shifted invertible sheaf along the
graph of $g$.

## Main results

* `DCAG.FieldKernels.exists_iso_pushforward_graph_of_baseChange`

## References

* [Stacks, Tags 056J, 05JU, 07T9, 02L4, 02KH, 05B2]
-/

public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open DCAG.Toric

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.FieldKernels

variable {k : Type u} [Field k] (k' : Type u) [Field k'] [Algebra k k'] {Z Y : Scheme.{u}}

/-- **Lemma 5.19** (`lem:descent-graph`).

Source statement: "Let $k$ be a field, $\overline{k}$ an algebraic closure of $k$, $Z$ a scheme of
finite presentation over $k$, $Y$ a separated scheme of finite presentation over $k$, and
$E\in D^b_{\operatorname{coh}}(Z \times_k Y)$.  Denote by
$t^\prime\colon (Z \times_k Y) \times_k \operatorname{Spec}(\overline{k}) \to Z \times_k Y$ the
projection.  Assume that there exist a morphism
$g^\prime\colon Z \times_k \operatorname{Spec}(\overline{k}) \to
Y \times_k \operatorname{Spec}(\overline{k})$ over $\overline{k}$, an invertible sheaf
$\mathcal{L}^\prime$ on $Z \times_k \operatorname{Spec}(\overline{k})$, and an integer $m$ such that
$\mathbf{L}(t^\prime)^\ast E \cong
\mathbf{R}(\operatorname{id}, g^\prime)_\ast \mathcal{L}^\prime[m]$.
Here $(\operatorname{id}, g^\prime)$ is the graph morphism of $g^\prime$ with target
$(Z \times_k Y) \times_k \operatorname{Spec}(\overline{k})$.  Then there exist a morphism
$g\colon Z \to Y$ over $k$ whose base change to $\overline{k}$ is $g^\prime$ and an invertible sheaf
$\mathcal{L}$ on $Z$ such that
$E \cong \mathbf{R}(\operatorname{id}_Z, g)_\ast \mathcal{L}[m]$."

The extension $k'$ of $k$ is arbitrary, $Z$ is any scheme over $k$, and $Y$ is quasi-compact and
separated over $k$. -/
@[paper Lan26n "lem:descent-graph"]
theorem exists_iso_pushforward_graph_of_baseChange (a : Z ⟶ Spec (.of k)) (b : Y ⟶ Spec (.of k))
    [QuasiCompact b] [IsSeparated b] (E : DerivedCategory (pullback a b).Modules)
    (hE : boundedCoherentDerived _ E)
    (g' : pullback a (fieldExtensionMap k k') ⟶ pullback b (fieldExtensionMap k k'))
    (w' : g' ≫ pullback.snd b (fieldExtensionMap k k') = pullback.snd a (fieldExtensionMap k k'))
    (L' : (pullback a (fieldExtensionMap k k')).Modules)
    (hL' : AlgebraicGeometry.SheafOfModules.IsInvertible
      (pullback a (fieldExtensionMap k k')).presheaf
      (pullback a (fieldExtensionMap k k')).ringCatSheaf.property L') (m : ℤ)
    (e : Nonempty ((derivedPullbackModules (productBaseChangeProj k' a b)).obj E ≅
      (derivedPushforwardModules (pullback.lift (𝟙 _) g' (by rw [Category.id_comp, w']))).obj
        ((inDegreeZero L')⟦m⟧))) :
    ∃ (g : Z ⟶ Y) (w : g ≫ b = a) (L : Z.Modules),
      ((fieldExtension k').map (Over.homMk g w : Over.mk a ⟶ Over.mk b)).left = g' ∧
      AlgebraicGeometry.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.property L ∧
      Nonempty (E ≅ (derivedPushforwardModules
        (pullback.lift (f := a) (g := b) (𝟙 Z) g (by rw [Category.id_comp, w]))).obj
          ((inDegreeZero L)⟦m⟧)) := by
  obtain ⟨e⟩ := e
  obtain ⟨s, L, hs, hst, hL, hE'⟩ := exists_section_iso_derivedPushforward_of_isPullback
    (isPullback_productBaseChangeProj_fst k' a b) E
    (boundedCoherentDerived_le_isQuasicoherent _ E hE) (fun i ↦ (hE.2 i).isFiniteType) _
    (pullback.lift_fst _ _ _) L' hL' m e
  have w : (s ≫ pullback.snd a b) ≫ b = a := by
    rw [Category.assoc, ← pullback.condition, reassoc_of% hs]
  have hs' : pullback.lift (𝟙 Z) (s ≫ pullback.snd a b) (by rw [Category.id_comp, w]) = s :=
    pullback.hom_ext (by simp [hs]) (by simp)
  refine ⟨s ≫ pullback.snd a b, w, L, pullback.hom_ext ?_ ?_, hL, ?_⟩
  · simpa using hst =≫ pullback.snd a b
  · simp [w']
  · rwa [hs']

end DCAG.FieldKernels
