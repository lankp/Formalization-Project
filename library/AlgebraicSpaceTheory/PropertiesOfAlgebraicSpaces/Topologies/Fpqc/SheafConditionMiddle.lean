/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fpqc/SheafConditionMiddle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; statements and proofs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvariantSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.Fpqc.SheafConditionExistence
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sections of an algebraic space along a flat morphism

Let $F$ be an algebraic space over $S$, let $U → F$ be an étale chart, let $f : T' → T$ be a
surjective, flat and quasi-compact morphism of the big fppf site of $S$, and let $c ∈ F(T')$. If the
base change $V = U ×_F T'$ of the chart comes from a scheme $W$ over $T$, compatibly with its
projection to $U$, then $c$ and a section of $F$ over $W$ agree.

## Main results

* `AlgebraicGeometry.Space.etale_of_isPullback_yoneda`,
  `AlgebraicGeometry.Space.isSeparated_of_isPullback_yoneda`: the base change of an étale chart with
  separated scheme along a section is étale and separated.
* `AlgebraicGeometry.BigFppfOver.exists_desc_of_surjective_flat_quasiCompact`: a surjective, flat
  and quasi-compact morphism of the site is an effective epimorphism.
* `AlgebraicGeometry.IsAlgebraicSpace.exists_compatible_section_of_isPullback`: the section over
  $W$.

## References

* [Stacks Project, Tag 0APL](https://stacks.math.columbia.edu/tag/0APL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace Space

variable {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U T' V : BigFppfOver B S hS}
  {u : yoneda.obj U ⟶ F} {c : yoneda.obj T' ⟶ F} {q : V ⟶ U} {p : V ⟶ T'}

/-- If $U → F$ is étale and $V = U ×_F T'$, then $V → T'$ is étale. -/
theorem etale_of_isPullback_yoneda
    (hu : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf u)
    (sq : IsPullback (yoneda.map q) (yoneda.map p) u c) :
    Etale ((BigFppfOver.toScheme B S hS).map p) :=
  hu.property c (yoneda.map q) p sq

/-- If $U$ is a separated scheme and $V = U ×_F T'$, then $V → T'$ is separated. -/
theorem isSeparated_of_isPullback_yoneda
    (hU : Scheme.IsSeparated ((BigFppfOver.toScheme B S hS).obj U))
    (sq : IsPullback (yoneda.map q) (yoneda.map p) u c) :
    _root_.AlgebraicGeometry.IsSeparated ((BigFppfOver.toScheme B S hS).map p) := by
  have hstable : ((MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  refine (isSeparated_yoneda_map_iff B S hS p).1 ?_
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf.diagonal)
    sq (isSeparated_of_isSeparatedOver B S hS (isSeparatedOver_yoneda_obj B S hS U hU) u)

end Space

namespace BigFppfOver

/-- Let $k : V → W$ be a surjective, flat and quasi-compact morphism of the big fppf site of $S$. A
morphism $b' : V → U$ whose composites with the two projections of $V ×_W V$ are equal factors
through $k$. -/
@[sga "3 X 4.3" "Existence"]
theorem exists_desc_of_surjective_flat_quasiCompact {V W U : BigFppfOver B S hS} {k : V ⟶ W}
    (hks : Surjective ((toScheme B S hS).map k)) (hkf : Flat ((toScheme B S hS).map k))
    (hkqc : QuasiCompact ((toScheme B S hS).map k)) (b' : V ⟶ U)
    (hinv : pullback.fst k k ≫ b' = pullback.snd k k ≫ b') :
    ∃ b : W ⟶ U, k ≫ b = b' := by
  have hinv' {Z : Scheme.{u}} (g₁ g₂ : Z ⟶ (toScheme B S hS).obj V)
      (hg : g₁ ≫ (toScheme B S hS).map k = g₂ ≫ (toScheme B S hS).map k) :
      g₁ ≫ (toScheme B S hS).map b' = g₂ ≫ (toScheme B S hS).map b' := by
    have hpb := (IsPullback.of_hasPullback k k).map (toScheme B S hS)
    simpa only [Functor.map_comp, ← Category.assoc, hpb.lift_fst, hpb.lift_snd] using
      hpb.lift g₁ g₂ hg ≫= congrArg (toScheme B S hS).map hinv
  have hfac := EffectiveEpi.fac ((toScheme B S hS).map k) ((toScheme B S hS).map b') hinv'
  set d := EffectiveEpi.desc ((toScheme B S hS).map k) ((toScheme B S hS).map b') hinv'
  have hinc {X Y : BigFppfOver B S hS} (g : X ⟶ Y) :
      (toScheme B S hS).map g ≫ B.inclusion.map Y.hom = B.inclusion.map X.hom :=
    (B.inclusion.map_comp _ _).symm.trans (congrArg B.inclusion.map (Over.w g))
  have hover : d ≫ B.inclusion.map U.hom = B.inclusion.map W.hom := by
    rw [← cancel_epi ((toScheme B S hS).map k), ← Category.assoc, hfac, hinc, hinc]
  refine ⟨Over.homMk (B.inclusion.preimage d) (B.inclusion.map_injective ?_), ?_⟩
  · rwa [Functor.map_comp, Functor.map_preimage]
  · refine Over.OverMorphism.ext (B.inclusion.map_injective ?_)
    simp only [Over.comp_left, Over.homMk_left, Functor.map_comp, Functor.map_preimage]
    exact hfac

end BigFppfOver

namespace IsAlgebraicSpace

variable {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let $f : T' → T$ be surjective, flat and quasi-compact, let $U → F$ be an étale chart and let
$V = U ×_F T'$ for a section $c$ of $F$ over $T'$, with $V → T'$ surjective. If $V = T' ×_T W$ for a
morphism $w : W → T$ of the site and $V → U$ is invariant for the two projections of $V ×_W V$, then
$w$ is a covering and there is a section of $F$ over $W$ that agrees with $c$. -/
theorem exists_compatible_section_of_isPullback {T T' U V W : BigFppfOver B S hS} {f : T' ⟶ T}
    (hfs : Surjective ((BigFppfOver.toScheme B S hS).map f))
    (hff : Flat ((BigFppfOver.toScheme B S hS).map f))
    (hfqc : QuasiCompact ((BigFppfOver.toScheme B S hS).map f))
    {u : yoneda.obj U ⟶ F} {c : yoneda.obj T' ⟶ F} {q : V ⟶ U} {p : V ⟶ T'}
    (sq : IsPullback (yoneda.map q) (yoneda.map p) u c)
    (hps : Surjective ((BigFppfOver.toScheme B S hS).map p))
    (hpe : Etale ((BigFppfOver.toScheme B S hS).map p))
    {k : V ⟶ W} {w : W ⟶ T} (hsq : IsPullback p k f w)
    (hinv : pullback.fst k k ≫ q = pullback.snd k k ≫ q) :
    Sieve.generate (Presieve.singleton w) ∈ BigFppfOver.topology B S hS T ∧
      ∃ a : F.obj (op W), ∀ ⦃Y : BigFppfOver B S hS⦄ (y : Y ⟶ W) (v : Y ⟶ T'),
        y ≫ w = v ≫ f → F.map y.op a = F.map v.op (yonedaEquiv c) := by
  have hsq' := hsq.map (BigFppfOver.toScheme B S hS)
  have : IsZariskiLocalAtTarget (@Etale.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.Etale)
  have hQf : (@Surjective.{u} ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
      ((BigFppfOver.toScheme B S hS).map f) := ⟨⟨hfs, hff⟩, hfqc⟩
  have hk (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
      (h : P ((BigFppfOver.toScheme B S hS).map f)) : P ((BigFppfOver.toScheme B S hS).map k) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq' h
  obtain ⟨b, hb⟩ := BigFppfOver.exists_desc_of_surjective_flat_quasiCompact
    (hk @Surjective hfs) (hk @Flat hff) (hk @QuasiCompact hfqc) q hinv
  refine ⟨Space.sieve_generate_singleton_mem_topology_over B S hS w
    (MorphismProperty.of_isPullback_of_descendsAlong hsq' hQf hps)
    (MorphismProperty.of_isPullback_of_descendsAlong hsq' hQf hpe),
    yonedaEquiv (yoneda.map b ≫ u), fun Y y v h ↦ ?_⟩
  obtain ⟨l, rfl, rfl⟩ : ∃ l : Y ⟶ V, l ≫ p = v ∧ l ≫ k = y :=
    ⟨hsq.lift v y h.symm, hsq.lift_fst _ _ _, hsq.lift_snd _ _ _⟩
  simp only [yonedaEquiv_naturality, Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc yoneda k, hb, sq.w]

end IsAlgebraicSpace

end AlgebraicGeometry

end
