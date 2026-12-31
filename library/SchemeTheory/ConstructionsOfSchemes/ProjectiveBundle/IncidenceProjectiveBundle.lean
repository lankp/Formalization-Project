/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.SubbundleTopChern.RankOneInputs
public import SchemeTheory.Divisors.RegularSection
public import SchemeTheory.Schemes.Modules.IncidencePairing

/-!
# The incidence hypersurface as a projective bundle over both sides

Let $\theta \colon F \to E$ be a morphism of modules of rank two on $X$, let $q \colon A \to X$ be a
scheme over $X$, and let $L$ be an invertible module on $A$. A morphism $t \colon q^*F^\vee \to L$
gives the section $s_1 \colon L^\vee \to q^*E$, and a morphism $t \colon q^*E \to L$ the section
$s_2 \colon L^\vee \to q^*F^\vee$. The hypersurface of $s_1$ in $A \times_X \mathbf{P}(E)$ is the
projective bundle of the cokernel of $s_1$, and likewise for $s_2$ in
$A \times_X \mathbf{P}(F^\vee)$. Both sections are regular, if their zero loci have codimension two.

## Main results

* `DCAG.RelativeProj.hasRegularCodimension_leftSection`,
  `DCAG.RelativeProj.hasRegularCodimension_rightSection`
* `DCAG.RelativeProj.isIso_morphismRestrict_leftSection`,
  `DCAG.RelativeProj.isIso_morphismRestrict_rightSection`

## References

* [JL22] Q. Jiang, N. C. Leung, *Derived categories of projectivizations and flops*, Theorem 3.1
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open DCAG.AlgebraicGeometry.ReflexiveModules

universe u

namespace DCAG.RelativeProj

variable {X A Z : Scheme.{u}} {q : A ⟶ X}

/-- The hypersurface of a section of a module of rank two in the projective bundle is the base
outside the zero locus of the section. -/
theorem isIso_morphismRestrict_of_isZeroLocus {E : X.Modules} [E.IsQuasicoherent] {N : A.Modules}
    [N.IsQuasicoherent] (hN : Scheme.Modules.IsFiniteLocallyFreeOfRank N 1)
    (hE : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E 2)
    {s : N ⟶ (Scheme.Modules.pullback q).obj E} {i : Z ⟶ A} [IsClosedImmersion i]
    (hi : IsZeroLocus s i) {P H : Scheme.{u}} {pr₁ : P ⟶ A} {pr₂ : P ⟶ projectiveBundle X E}
    (sq : IsPullback pr₁ pr₂ q (projectiveBundleToBase X E)) {ι : H ⟶ P} [Mono ι]
    (hι : IsZeroLocus (pullbackPairing sq.w s (tautologicalDatumUniv E)) ι)
    (U : A.Opens) (hU : Disjoint (U : Set A) (Set.range i)) : IsIso ((ι ≫ pr₁) ∣_ U) := by
  have hE' := (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).2
    (isFiniteLocallyFreeOfRank_pullback_obj q E 2 hE)
  have := DCAG.Chow.isFinitePresentation_of_isFiniteLocallyFree _
    ((Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).1 hE').isFiniteLocallyFree
  have := isFiniteType_cokernel s (SheafOfModules.instIsFiniteTypeOfIsFinitePresentation _)
  obtain ⟨e, he⟩ := exists_iso_projectiveBundle_of_isZeroLocus (cokernel.condition s)
    (cokernelIsCokernel s) sq hι
  have := hi.isIso_projectiveBundleToBase_morphismRestrict hN hE' (ShortComplex.exact_cokernel s)
    U hU
  rw [← he, morphismRestrict_comp]
  have h' := (MorphismProperty.isomorphisms Scheme.{u}).of_isPullback
    (isPullback_morphismRestrict e.hom (projectiveBundleToBase A (cokernel s) ⁻¹ᵁ U)).flip
      (inferInstanceAs (IsIso e.hom))
  exact IsIso.comp_isIso' h' this

/-- The dual of an invertible module is quasi-coherent. -/
theorem isQuasicoherent_dualSheaf {L : A.Modules}
    (hL : SheafOfModules.IsInvertible A.sheaf.obj A.ringCatSheaf.property L) :
    (dualSheaf L).IsQuasicoherent :=
  have := DCAG.Chow.isInvertible_dualSheaf L
  AlgebraicGeometry.isQuasicoherent_of_isInvertible (dualSheaf L)

/-- The dual of an invertible module has rank one. -/
theorem isFiniteLocallyFreeOfRank_dualSheaf_one {L : A.Modules}
    (hL : SheafOfModules.IsInvertible A.sheaf.obj A.ringCatSheaf.property L) :
    Scheme.Modules.IsFiniteLocallyFreeOfRank (dualSheaf L) 1 :=
  (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).2
    ((SheafOfModules.isInvertible_iff_isFiniteLocallyFreeOfRank_one _).1
      (DCAG.Chow.isInvertible_dualSheaf L))

variable {F E : X.Modules} (hF : SheafOfModules.IsFiniteLocallyFree.{u, u, u} F)
  (hF' : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (dualSheaf F) 2)
  (hE : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E 2) (θ : F ⟶ E) {L : A.Modules}
  (hL : SheafOfModules.IsInvertible A.sheaf.obj A.ringCatSheaf.property L)
  {i : Z ⟶ A} [IsClosedImmersion i] {P H : Scheme.{u}} {pr₁ : P ⟶ A}

section Left

variable [IsIso (toDoubleDual ((Scheme.Modules.pullback q).obj F))]
  {t : (Scheme.Modules.pullback q).obj (dualSheaf F) ⟶ L}
  (hi : IsZeroLocus ((Scheme.Modules.pullback q).map (dualMap θ) ≫ t) i)

omit [IsClosedImmersion i] in
include hE hL hi in
/-- The zero locus of the section $s_1$. -/
theorem isZeroLocus_leftSection : IsZeroLocus (leftSection hF θ t) i :=
  hi.congr fun f ↦ pullback_map_leftSection_eq_zero_iff hF hE.isFiniteLocallyFree θ
    (DCAG.Divisors.isFiniteLocallyFree_of_isInvertible A L) t f

include hF hE hL hi in
/-- **The section $s_1$ is regular**, if its zero locus has codimension two. -/
theorem hasRegularCodimension_leftSection [E.IsQuasicoherent] {k : Type u} [Field k]
    [IrreducibleSpace A]
    (f : A ⟶ Spec (.of k)) [LocallyOfFiniteType f] (hA : IsCohenMacaulay A)
    (hd : topologicalKrullDim Z + 2 ≤ topologicalKrullDim A) : HasRegularCodimension i 2 := by
  have h := isFiniteLocallyFreeOfRank_pullback_obj q E 2 hE
  have := isQuasicoherent_dualSheaf hL
  exact (isZeroLocus_leftSection hF hE θ hL hi).hasRegularCodimension
    (isFiniteLocallyFreeOfRank_dualSheaf_one hL)
    ((Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).2 h) f hA hd

include hE hL hi in
/-- **The hypersurface over the first side**: outside the zero locus of $s_1$, the hypersurface in
$A \times_X \mathbf{P}(E)$ is $A$. -/
theorem isIso_morphismRestrict_leftSection [E.IsQuasicoherent] {pr₂ : P ⟶ projectiveBundle X E}
    (sq : IsPullback pr₁ pr₂ q (projectiveBundleToBase X E)) {ι : H ⟶ P} [Mono ι]
    (hι : IsZeroLocus (pullbackPairing sq.w (leftSection hF θ t) (tautologicalDatumUniv E)) ι)
    (U : A.Opens) (hU : Disjoint (U : Set A) (Set.range i)) : IsIso ((ι ≫ pr₁) ∣_ U) :=
  have := isQuasicoherent_dualSheaf hL
  isIso_morphismRestrict_of_isZeroLocus (isFiniteLocallyFreeOfRank_dualSheaf_one hL) hE
    (isZeroLocus_leftSection hF hE θ hL hi) sq hι U hU

end Left

section Right

variable {t : (Scheme.Modules.pullback q).obj E ⟶ L}
  (hi : IsZeroLocus ((Scheme.Modules.pullback q).map θ ≫ t) i)

omit [IsClosedImmersion i] in
include hL hi in
/-- The zero locus of the section $s_2$. -/
theorem isZeroLocus_rightSection : IsZeroLocus (rightSection hF θ t) i :=
  hi.congr fun f ↦ pullback_map_rightSection_eq_zero_iff hF θ
    (DCAG.Divisors.isFiniteLocallyFree_of_isInvertible A L) t f

include hF hF' hL hi in
/-- **The section $s_2$ is regular**, if its zero locus has codimension two. -/
theorem hasRegularCodimension_rightSection [(dualSheaf F).IsQuasicoherent] {k : Type u} [Field k]
    [IrreducibleSpace A] (f : A ⟶ Spec (.of k)) [LocallyOfFiniteType f] (hA : IsCohenMacaulay A)
    (hd : topologicalKrullDim Z + 2 ≤ topologicalKrullDim A) : HasRegularCodimension i 2 :=
  have := isQuasicoherent_dualSheaf hL
  (isZeroLocus_rightSection hF θ hL hi).hasRegularCodimension
    (isFiniteLocallyFreeOfRank_dualSheaf_one hL)
    ((Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).2
      (isFiniteLocallyFreeOfRank_pullback_obj q _ 2 hF')) f hA hd

include hF' hL hi in
/-- **The hypersurface over the second side**: outside the zero locus of $s_2$, the hypersurface in
$A \times_X \mathbf{P}(F^\vee)$ is $A$. -/
theorem isIso_morphismRestrict_rightSection [(dualSheaf F).IsQuasicoherent]
    {pr₂ : P ⟶ projectiveBundle X (dualSheaf F)}
    (sq : IsPullback pr₁ pr₂ q (projectiveBundleToBase X (dualSheaf F))) {ι : H ⟶ P} [Mono ι]
    (hι : IsZeroLocus (pullbackPairing sq.w (rightSection hF θ t)
      (tautologicalDatumUniv (dualSheaf F))) ι)
    (U : A.Opens) (hU : Disjoint (U : Set A) (Set.range i)) : IsIso ((ι ≫ pr₁) ∣_ U) :=
  have := isQuasicoherent_dualSheaf hL
  isIso_morphismRestrict_of_isZeroLocus (isFiniteLocallyFreeOfRank_dualSheaf_one hL) hF'
    (isZeroLocus_rightSection hF θ hL hi) sq hι U hU

end Right

end DCAG.RelativeProj
