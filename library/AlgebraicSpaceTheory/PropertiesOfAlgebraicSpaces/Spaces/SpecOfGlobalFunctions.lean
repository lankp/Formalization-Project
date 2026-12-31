/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SpecOfGlobalFunctions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtalePresentation
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalFunctionsSmall
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismToAffineScheme
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteProperties
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.SitesAndSheaves.CoproductUniversality

/-!
# The morphism from an algebraic space to the spectrum of its ring of functions

A ring homomorphism from $A$ to the global functions of an algebraic space $X$ gives a morphism $X
\to \operatorname{Spec} A$.

## Main definitions

* `AlgebraicGeometry.Space.schemePoints`: the functor of points of a scheme on the big fppf site.
* `AlgebraicGeometry.Space.specMapOfGlobalHom`: the morphism $Y \to \operatorname{Spec} A$ for a
  scheme $Y$.

## Main results

* `AlgebraicGeometry.Space.exists_specMap_of_globalHom`: the morphism for an algebraic space.

## References

* [Stacks Project, Tag 0262](https://stacks.math.columbia.edu/tag/0262)
* [Stacks Project, Tag 03G6](https://stacks.math.columbia.edu/tag/03G6)
* [Stacks Project, Tag 05Z1](https://stacks.math.columbia.edu/tag/05Z1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The functor of points of a scheme on the big fppf site over $S$. It is an abbreviation, since
its sections are morphisms of schemes. -/
abbrev schemePoints (T : Scheme.{u}) : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u :=
  (BigFppfOver.toScheme B S hS).op ⋙ yoneda.obj T

/-- The functor of points of a scheme is a sheaf for the fppf topology. -/
theorem isSheaf_schemePoints (T : Scheme.{u}) :
    Presheaf.IsSheaf (BigFppfOver.topology B S hS) (schemePoints B S hS T) := by
  have _ := BigFppfOver.toScheme_isContinuous B S hS
  have hT : Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj T) :=
    (isSheaf_iff_isSheaf_of_type _ _).2
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
        (J := Scheme.fppfTopology) (yoneda.obj T))
  exact (BigFppfOver.toScheme B S hS).op_comp_isSheaf_of_isSheaf
    (BigFppfOver.topology B S hS) Scheme.fppfTopology _ hT

/-- The morphism of schemes $Y \to \operatorname{Spec} A$ given by a ring homomorphism $A \to
\Gamma(Y, \mathcal O_Y)$. -/
def specMapOfGlobalHom {Y : Scheme.{u}} (A : Type u) [CommRing A] (ψ : A →+* Γ(Y, ⊤)) :
    Y ⟶ Spec (CommRingCat.of A) :=
  Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ)

/-- The morphism $Y \to \operatorname{Spec} A$ given by a ring homomorphism is compatible with
morphisms $Y' \to Y$. -/
theorem comp_specMapOfGlobalHom {Y Y' : Scheme.{u}} (A : Type u) [CommRing A]
    (g : Y' ⟶ Y) (ψ : A →+* Γ(Y, ⊤)) :
    g ≫ specMapOfGlobalHom A ψ = specMapOfGlobalHom A (g.appTop.hom.comp ψ) := by
  rw [specMapOfGlobalHom, ← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc,
    specMapOfGlobalHom, ← Spec.map_comp]
  rfl

/-- Let $Q$ be a sheaf and $k_V \colon V \to Q$ a family of morphisms for the étale charts $V$ of an
algebraic space $X$, compatible with the morphisms of charts.  Then $k_U$ for the chosen atlas $U$
factors through $X$. -/
private theorem exists_comp_eq_of_atlas (X : AlgebraicSpaces B S hS)
    {Q : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hQ : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Q)
    (k : ∀ V : SmallEtale B S hS X.1, yoneda.obj V.1.left ⟶ Q)
    (hk : ∀ {V W : SmallEtale B S hS X.1} (g : V ⟶ W),
      yoneda.map ((SmallEtale.toOver B S hS X.1).map g) ≫ k W = k V) :
    ∃ p : X.1 ⟶ Q, (chosenAtlasKernelPair B S hS X).f ≫ p =
      k (chartFromEtaleHom B S hS X _ _ (chosenAtlasKernelPair B S hS X).etale) := by
  let J := BigFppfOver.topology B S hS
  let D := chosenAtlasKernelPair B S hS X
  let AC := chartFromEtaleHom B S hS X D.U D.f D.etale
  let RC := chartFromEtaleHom B S hS X D.R (yoneda.map D.t ≫ D.f)
    (chart_preimage_etale B S hS X D.f D.etale D.t D.tEtale)
  let tC : RC ⟶ AC := ObjectProperty.homMk (CostructuredArrow.homMk D.t rfl)
  let sC : RC ⟶ AC := ObjectProperty.homMk (CostructuredArrow.homMk D.s D.pullback.w.symm)
  have hwk : yoneda.map D.t ≫ k AC = yoneda.map D.s ≫ k AC := (hk tC).trans (hk sC).symm
  obtain ⟨hR, hU, ⟨hc⟩⟩ := isCoequalizer_of_surjectiveEtale B S hS D.f D.t D.s D.pullback
    X.property D.surjective D.etale
  let RF : Sheaf J (Type u) := ⟨yoneda.obj D.R, hR⟩
  let UF : Sheaf J (Type u) := ⟨yoneda.obj D.U, hU⟩
  let kk : UF ⟶ ⟨Q, hQ⟩ := ⟨k AC⟩
  have hw : (⟨yoneda.map D.t⟩ : RF ⟶ UF) ≫ kk = (⟨yoneda.map D.s⟩ : RF ⟶ UF) ≫ kk :=
    Sheaf.hom_ext hwk
  exact ⟨(hc.desc (Cofork.ofπ kk hw)).hom,
    congrArg (fun z ↦ z.hom) (hc.fac (Cofork.ofπ kk hw) WalkingParallelPair.one)⟩

/-- Let $p \colon X \to Q$ be a morphism and $k_V \colon V \to Q$ a compatible family of morphisms
for the étale charts $V$ of $X$, such that $k_U$ is the composite with $p$ for the chosen atlas $U$.
If the restriction of sections of $Q$ along surjective étale morphisms is injective, then $k_V$ is
the composite with $p$ for every $V$. -/
private theorem comp_eq_of_atlas_comp_eq (X : AlgebraicSpaces B S hS)
    {Q : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hQ : ∀ {W V : BigFppfOver B S hS} (j : W ⟶ V),
      Surjective ((BigFppfOver.toScheme B S hS).map j) →
      Etale ((BigFppfOver.toScheme B S hS).map j) → Function.Injective (Q.map j.op))
    (k : ∀ V : SmallEtale B S hS X.1, yoneda.obj V.1.left ⟶ Q)
    (hk : ∀ {V W : SmallEtale B S hS X.1} (g : V ⟶ W),
      yoneda.map ((SmallEtale.toOver B S hS X.1).map g) ≫ k W = k V)
    (p : X.1 ⟶ Q) (hp : (chosenAtlasKernelPair B S hS X).f ≫ p =
      k (chartFromEtaleHom B S hS X _ _ (chosenAtlasKernelPair B S hS X).etale))
    (V : SmallEtale B S hS X.1) : V.1.hom ≫ p = k V := by
  let D := chosenAtlasKernelPair B S hS X
  let i := D.etale.1.fst' V.1.hom
  let j := D.etale.1.snd V.1.hom
  let hpull := D.etale.1.isPullback' V.1.hom
  have hjEtale := D.etale.property V.1.hom (yoneda.map i) j hpull
  let AC := chartFromEtaleHom B S hS X D.U D.f D.etale
  let WC := chartFromEtaleHom B S hS X _ (yoneda.map j ≫ V.1.hom)
    (chart_preimage_etale B S hS X V.1.hom V.2 j hjEtale)
  let iC : WC ⟶ AC := ObjectProperty.homMk (CostructuredArrow.homMk i hpull.w)
  let jC : WC ⟶ V := ObjectProperty.homMk (CostructuredArrow.homMk j rfl)
  have hlocal : yoneda.map j ≫ V.1.hom ≫ p = yoneda.map j ≫ k V := by
    rw [← Category.assoc, ← hpull.w, Category.assoc, hp]
    exact (hk iC).trans (hk jC).symm
  have he := congrArg yonedaEquiv hlocal
  rw [← yonedaEquiv_naturality, ← yonedaEquiv_naturality] at he
  exact yonedaEquiv.injective
    (hQ j (D.surjective.property V.1.hom (yoneda.map i) j hpull) hjEtale he)

/-- A ring homomorphism $\varphi \colon A \to \Gamma(X, \mathcal O_X)$ for an algebraic space $X$
gives a morphism $X \to \operatorname{Spec} A$, whose restriction to an étale chart $V$ is the
morphism of schemes given by $A \to \Gamma(V, \mathcal O_V)$. -/
theorem exists_specMap_of_globalHom (X : AlgebraicSpaces B S hS) (A : Type u) [CommRing A]
    (φ : A →+* globalFunctions B S hS X.1) :
    ∃ p : X.1 ⟶ schemePoints B S hS (Spec (CommRingCat.of A)),
      ∀ V : SmallEtale B S hS X.1,
        yonedaEquiv (V.1.hom ≫ p) =
          specMapOfGlobalHom A ((globalFunctionsChartRestriction B S hS X V).comp φ) := by
  let Q := schemePoints B S hS (Spec (CommRingCat.of A))
  let r (V : SmallEtale B S hS X.1) : Q.obj (op V.1.left) :=
    specMapOfGlobalHom A ((globalFunctionsChartRestriction B S hS X V).comp φ)
  have hk {V W : SmallEtale B S hS X.1} (g : V ⟶ W) :
      yoneda.map ((SmallEtale.toOver B S hS X.1).map g) ≫ yonedaEquiv.symm (r W) =
        yonedaEquiv.symm (r V) := by
    rw [yonedaEquiv_symm_naturality_left]
    refine congrArg yonedaEquiv.symm ((comp_specMapOfGlobalHom A
      ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS X.1).map g)) _).trans ?_)
    refine congrArg (specMapOfGlobalHom A) ?_
    ext a
    exact congrFun (globalFunctionsChartRestriction_naturality B S hS X g) (φ a)
  obtain ⟨p, hp⟩ := exists_comp_eq_of_atlas B S hS X (isSheaf_schemePoints B S hS _)
    (fun V ↦ yonedaEquiv.symm (r V)) hk
  refine ⟨p, fun V ↦ (congrArg yonedaEquiv (comp_eq_of_atlas_comp_eq B S hS X (Q := Q)
    (fun j hj hj' ↦ ?_) (fun V ↦ yonedaEquiv.symm (r V)) hk p hp V)).trans
      (Equiv.apply_symm_apply _ _)⟩
  have : Epi ((BigFppfOver.toScheme B S hS).map j) := Flat.epi_of_flat_of_surjective _
  exact fun a b hab ↦ (cancel_epi ((BigFppfOver.toScheme B S hS).map j)).1 hab

end AlgebraicGeometry.Space
