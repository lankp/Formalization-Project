/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.DivisorSheaf.Multiples
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatAmple.Defs
public import StacksFrontier.AlgebraicGeometry.AmplePullback.Affine
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RelativeRegularImmersion.Containing
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.DivisorDegreeTwist
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Positivity

/-!
# Ampleness and degrees of `ℚ`-Cartier divisors

Let `V` be a normal locally Noetherian scheme and `D` a `ℚ`-divisor on `V`.  Whether `D` is ample
does not depend on the integer `r` for which $rD$ is Cartier, and neither does the degree of `D` on
a curve in a fibre of a proper morphism.  The degree is additive in `D`, it is the intersection
number of the curve with the invertible module, and it is positive if `D` is ample.

## Main results

* `AlgebraicGeometry.isRatAmple_iff_isAmple_divisorSheaf`: the independence of `r` for ampleness.
* `AlgebraicGeometry.isRelativelyAmple_iff_isAmple_of_isAffine`: over an affine scheme, a module is
  relatively ample if and only if it is ample.
* `AlgebraicGeometry.relativeCurveDegree_eq_of_toRat_eq`: the independence of `r` for the degree.
* `AlgebraicGeometry.invertibleCurveDegree_pullback_eq_intersectionNumber`: degrees on curves in
  fibres as intersection numbers.
* `AlgebraicGeometry.relativeCurveDegree_add`: the degree is additive.
* `AlgebraicGeometry.invertibleCurveDegree_divisorSheaf_neg`: the degree of $-D$.
* `AlgebraicGeometry.relativeCurveDegree_pos`: the degree of an ample divisor is positive.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 10.5
  and Remark 10.6.

## Tags

ample divisor, Cartier divisor, degree, curve
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {V X : Scheme.{u}}

/-- **Remark 10.6** (`rem:klt-models-divisors`), relative ampleness: over an affine scheme, an
invertible module is relatively ample if and only if it is ample.

Source statement: "Moreover, an invertible $\mathcal{O}_V$-module is ample if, and only if, it is
relatively ample for $\rho$ [Stacks, Tag 01VK]."

In the source, `X` is the spectrum of a local ring and $\rho$ is projective; it is only needed that
`X` is affine.  This is `Stacks.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple` of AxiomMath.
-/
@[paper Lan26m "rem:klt-models-divisors" "(relative ampleness)"]
theorem isRelativelyAmple_iff_isAmple_of_isAffine [IsAffine X] (h : V ⟶ X) (L : V.Modules)
    [SheafOfModules.IsInvertible V.presheaf V.ringCatSheaf.2 L] :
    Stacks.RelativeAmple.IsRelativelyAmple h L ↔ Scheme.Modules.IsAmple V L :=
  (Stacks.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple h L).trans
    (Stacks.AmpleBridge.isAmple_iff_isAmple V L)

/-- If $rD$ and $r'D$ have integral coefficients, then $r'(rD) = r(r'D)$ as Weil divisors with
integral coefficients. -/
theorem AlgebraicCycle.nsmul_eq_nsmul_of_toRat_eq {D : AlgebraicCycle V ℚ}
    {E E' : AlgebraicCycle V ℤ} {r r' : ℕ} (hE : E.toRat = r • D) (hE' : E'.toRat = r' • D) :
    r' • E = r • E' := by
  ext x
  have h := DFunLike.congr_fun hE x
  have h' := DFunLike.congr_fun hE' x
  simp only [toRat_apply, Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply,
    nsmul_eq_mul] at h h' ⊢
  have : ((r' * E x : ℤ) : ℚ) = (r * E' x : ℤ) := by
    push_cast
    rw [h, h']
    ring
  exact_mod_cast this

variable [IsNormal V] [IsLocallyNoetherian V]

/-- An ample `ℚ`-divisor is `ℚ`-Cartier. -/
theorem IsRatAmple.isRatCartier {D : AlgebraicCycle V ℚ} (hD : IsRatAmple D) : IsRatCartier D := by
  obtain ⟨r, E, hr, hE, hl, -⟩ := hD
  exact isRatCartier_iff_exists_isLocallyPrincipal.2 ⟨r, E, hr, hE, hl⟩

/-- For a locally principal divisor `E` and $k \geq 1$, the module $\mathcal{O}_V(kE)$ is ample if
and only if $\mathcal{O}_V(E)$ is ample ([Stacks, Tag 01PT]). -/
theorem AlgebraicCycle.IsLocallyPrincipal.isAmple_divisorSheaf_nsmul_iff {E : AlgebraicCycle V ℤ}
    (hE : E.IsLocallyPrincipal) {k : ℕ} (hk : 0 < k)
    [SheafOfModules.IsInvertible V.presheaf V.ringCatSheaf.2 (divisorSheaf E)]
    [SheafOfModules.IsInvertible V.presheaf V.ringCatSheaf.2 (divisorSheaf (k • E))] :
    Scheme.Modules.IsAmple V (divisorSheaf (k • E)) ↔
      Scheme.Modules.IsAmple V (divisorSheaf E) := by
  obtain ⟨e⟩ := hE.nonempty_tensorPower_iso k
  rw [isAmple_iff_tensorPower_isAmple V (divisorSheaf E) k hk]
  exact (isAmple_iff_of_moduleIso e).symm

/-- **Remark 10.6** (`rem:klt-models-divisors`), the independence of `r`: if $E = rD$ is Cartier for
an integer $r \geq 1$, then `D` is ample if and only if $\mathcal{O}_V(E)$ is ample.

Source statement: "Whether $D$ is $\rho$-ample does not depend on the integer $r$ of [Definition
10.5] [Stacks, Tag 01PT]." -/
@[paper Lan26m "rem:klt-models-divisors" "(independence of r)"]
theorem isRatAmple_iff_isAmple_divisorSheaf {D : AlgebraicCycle V ℚ} {E : AlgebraicCycle V ℤ}
    {r : ℕ} (hr : 0 < r) (hE : E.toRat = r • D) (hl : E.IsLocallyPrincipal)
    [SheafOfModules.IsInvertible V.presheaf V.ringCatSheaf.2 (divisorSheaf E)] :
    IsRatAmple D ↔ Scheme.Modules.IsAmple V (divisorSheaf E) := by
  refine ⟨?_, fun h ↦ ⟨r, E, hr, hE, hl, ‹_›, h⟩⟩
  rintro ⟨r', E', hr', hE', hl', hi', h⟩
  have := (hl.nsmul r').isInvertible_divisorSheaf
  have := (hl'.nsmul r).isInvertible_divisorSheaf
  have key : Scheme.Modules.IsAmple V (divisorSheaf (r' • E)) := by
    have h1 := (hl'.isAmple_divisorSheaf_nsmul_iff hr).2 h
    refine (isAmple_iff_of_moduleIso (eqToIso (congrArg divisorSheaf
      (AlgebraicCycle.nsmul_eq_nsmul_of_toRat_eq hE hE')))).2 h1
  exact (hl.isAmple_divisorSheaf_nsmul_iff hr').1 key

section Degree

variable (h : V ⟶ X) [IsProper h] {w : X} {C : Scheme.{u}} (i : C ⟶ h.fiber w)
  [IsClosedImmersion i] (hC : topologicalKrullDim C ≤ 1) {D D' : AlgebraicCycle V ℚ}
  {E E' F : AlgebraicCycle V ℤ}

omit [IsNormal V] [IsLocallyNoetherian V] in
/-- **Remark 10.6** (`rem:klt-models-divisors`), intersection numbers: for an invertible module `L`
on `V` and a curve `C` in a fibre, the degree of the restriction of `L` to `C` is the intersection
number of `C` with the restriction of `L` to the fibre.

Source statement: "By [Stacks, Tag 0BEY], the degree of an invertible module on a curve $C$ in a
fiber of $\rho$ equals its intersection number with $C$."

For an invertible module on the fibre this is
`AlgebraicGeometry.intersectionNumber_one_eq_invertibleCurveDegree` of AxiomMath. -/
@[paper Lan26m "rem:klt-models-divisors" "(intersection numbers)"]
theorem invertibleCurveDegree_pullback_eq_intersectionNumber (L : V.Modules)
    [SheafOfModules.IsInvertible V.presheaf V.ringCatSheaf.2 L] :
    invertibleCurveDegree (X.residueField w) (i ≫ h.fiberToSpecResidueField w) hC
        ((Scheme.Modules.pullback (i ≫ h.fiberι w)).obj L) =
      intersectionNumber (X.residueField w) (h.fiberToSpecResidueField w) i 1 hC
        (fun _ ↦ (Scheme.Modules.pullback (h.fiberι w)).obj L) := by
  rw [intersectionNumber_one_eq_invertibleCurveDegree]
  exact invertibleCurveDegree_eq_of_iso _ _ hC
    ((Scheme.Modules.pullbackComp i (h.fiberι w)).app L).symm

/-- The degree of `D` on `C` is $\frac{1}{r}$ times the intersection number of $\mathcal{O}_V(rD)$
with `C` on the fibre. -/
theorem relativeCurveDegree_eq_intersectionNumber (r : ℕ)
    [SheafOfModules.IsInvertible V.presheaf V.ringCatSheaf.2 (divisorSheaf E)] :
    relativeCurveDegree h E r i hC =
      (intersectionNumber (X.residueField w) (h.fiberToSpecResidueField w) i 1 hC
        (fun _ ↦ (Scheme.Modules.pullback (h.fiberι w)).obj (divisorSheaf E)) : ℚ) / r := by
  rw [← invertibleCurveDegree_pullback_eq_intersectionNumber, relativeCurveDegree]

/-- If $E + E' = F$ for locally principal divisors, then the degrees of the sheaves on a curve add
([Stacks, Tag 0AYX]). -/
theorem invertibleCurveDegree_divisorSheaf_add (k : Type u) [Field k] (p : C ⟶ Spec (.of k))
    [IsProper p] (g : C ⟶ V) (hE : E.IsLocallyPrincipal) (hE' : E'.IsLocallyPrincipal)
    (hF : E + E' = F) [SheafOfModules.IsInvertible V.presheaf V.ringCatSheaf.2 (divisorSheaf E)]
    [SheafOfModules.IsInvertible V.presheaf V.ringCatSheaf.2 (divisorSheaf E')]
    [SheafOfModules.IsInvertible V.presheaf V.ringCatSheaf.2 (divisorSheaf F)] :
    invertibleCurveDegree k p hC ((Scheme.Modules.pullback g).obj (divisorSheaf F)) =
      invertibleCurveDegree k p hC ((Scheme.Modules.pullback g).obj (divisorSheaf E)) +
        invertibleCurveDegree k p hC ((Scheme.Modules.pullback g).obj (divisorSheaf E')) := by
  subst hF
  obtain ⟨a⟩ := nonempty_tensor_divisorSheaf_iso hE hE'
  let e := (Scheme.Modules.pullback g).mapIso a.symm ≪≫
    pullbackTensorObjIso g (divisorSheaf E) (divisorSheaf E')
  have : SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 _ :=
    Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry C.presheaf C.ringCatSheaf.2 _ |>.1 <|
      Stacks.SheafOfModules.Invertible.isInvertible_of_iso C.presheaf C.ringCatSheaf.2 e
  exact (invertibleCurveDegree_eq_of_iso k p hC e).trans
    (invertibleCurveDegree_tensorSheaf_eq_add k p hC _ _)

/-- The degree of $\mathcal{O}_V(-E)$ on a curve is the negative of that of $\mathcal{O}_V(E)$. -/
theorem invertibleCurveDegree_divisorSheaf_neg (k : Type u) [Field k] (p : C ⟶ Spec (.of k))
    [IsProper p] (g : C ⟶ V) (hE : E.IsLocallyPrincipal)
    [SheafOfModules.IsInvertible V.presheaf V.ringCatSheaf.2 (divisorSheaf E)]
    [SheafOfModules.IsInvertible V.presheaf V.ringCatSheaf.2 (divisorSheaf (-E))] :
    invertibleCurveDegree k p hC ((Scheme.Modules.pullback g).obj (divisorSheaf (-E))) =
      -invertibleCurveDegree k p hC ((Scheme.Modules.pullback g).obj (divisorSheaf E)) := by
  have h0 := AlgebraicCycle.IsLocallyPrincipal.zero (W := V)
  have := h0.isInvertible_divisorSheaf
  have h1 := invertibleCurveDegree_divisorSheaf_add hC k p g hE hE.neg (add_neg_cancel E)
  have h2 := invertibleCurveDegree_divisorSheaf_add hC k p g h0 h0 (add_zero 0)
  linarith

/-- The degree of $\mathcal{O}_V(nE)$ on a curve is `n` times that of $\mathcal{O}_V(E)$. -/
theorem invertibleCurveDegree_divisorSheaf_nsmul (k : Type u) [Field k] (p : C ⟶ Spec (.of k))
    [IsProper p] (g : C ⟶ V) (hE : E.IsLocallyPrincipal) (n : ℕ)
    [SheafOfModules.IsInvertible V.presheaf V.ringCatSheaf.2 (divisorSheaf E)]
    [hn : SheafOfModules.IsInvertible V.presheaf V.ringCatSheaf.2 (divisorSheaf (n • E))] :
    invertibleCurveDegree k p hC ((Scheme.Modules.pullback g).obj (divisorSheaf (n • E))) =
      n * invertibleCurveDegree k p hC ((Scheme.Modules.pullback g).obj (divisorSheaf E)) := by
  revert hn
  induction n with
  | zero =>
    intro hn
    simpa using invertibleCurveDegree_divisorSheaf_add hC k p g (hE.nsmul 0) (hE.nsmul 0)
      (add_nsmul E 0 0).symm
  | succ n ih =>
    intro hn
    have := (hE.nsmul n).isInvertible_divisorSheaf
    rw [invertibleCurveDegree_divisorSheaf_add hC k p g (hE.nsmul n) hE (succ_nsmul E n).symm, ih]
    push_cast
    ring

/-- **Definition 10.5** (`def:klt-models-divisors`), the degree is well defined: if $E = rD$ and
$E' = r'D$ are Cartier for integers $r, r' \geq 1$, then
$\frac{1}{r}\deg(\mathcal{O}_V(E)|_C) = \frac{1}{r'}\deg(\mathcal{O}_V(E')|_C)$. -/
theorem relativeCurveDegree_eq_of_toRat_eq {r r' : ℕ} (hr : 0 < r) (hr' : 0 < r')
    (hE : E.toRat = r • D) (hE' : E'.toRat = r' • D) (hl : E.IsLocallyPrincipal)
    (hl' : E'.IsLocallyPrincipal)
    [SheafOfModules.IsInvertible V.presheaf V.ringCatSheaf.2 (divisorSheaf E)]
    [SheafOfModules.IsInvertible V.presheaf V.ringCatSheaf.2 (divisorSheaf E')] :
    relativeCurveDegree h E r i hC = relativeCurveDegree h E' r' i hC := by
  have := (hl.nsmul r').isInvertible_divisorSheaf
  have := (hl'.nsmul r).isInvertible_divisorSheaf
  have h1 := invertibleCurveDegree_divisorSheaf_nsmul hC (X.residueField w)
    (i ≫ h.fiberToSpecResidueField w) (i ≫ h.fiberι w) hl r'
  have h2 := invertibleCurveDegree_divisorSheaf_nsmul hC (X.residueField w)
    (i ≫ h.fiberToSpecResidueField w) (i ≫ h.fiberι w) hl' r
  have h3 := invertibleCurveDegree_eq_of_iso (X.residueField w) (i ≫ h.fiberToSpecResidueField w) hC
    ((Scheme.Modules.pullback (i ≫ h.fiberι w)).mapIso
    (eqToIso (congrArg divisorSheaf (AlgebraicCycle.nsmul_eq_nsmul_of_toRat_eq hE hE'))))
  rw [h1, h2] at h3
  have hr0 : (r : ℚ) ≠ 0 := by positivity
  have hr0' : (r' : ℚ) ≠ 0 := by positivity
  rw [relativeCurveDegree, relativeCurveDegree, div_eq_div_iff hr0 hr0', mul_comm,
    mul_comm _ (r : ℚ)]
  exact_mod_cast h3

/-- The degree is additive: if $rD$ and $r'D'$ are Cartier and $F = r'(rD) + r(r'D')$, then the
degree of $D + D' = \frac{1}{rr'}F$ on `C` is the sum of the degrees of `D` and `D'`. -/
theorem relativeCurveDegree_add {r r' : ℕ} (hr : 0 < r) (hr' : 0 < r') (hl : E.IsLocallyPrincipal)
    (hl' : E'.IsLocallyPrincipal) (hF : r' • E + r • E' = F)
    [SheafOfModules.IsInvertible V.presheaf V.ringCatSheaf.2 (divisorSheaf E)]
    [SheafOfModules.IsInvertible V.presheaf V.ringCatSheaf.2 (divisorSheaf E')]
    [SheafOfModules.IsInvertible V.presheaf V.ringCatSheaf.2 (divisorSheaf F)] :
    relativeCurveDegree h F (r * r') i hC =
      relativeCurveDegree h E r i hC + relativeCurveDegree h E' r' i hC := by
  have := (hl.nsmul r').isInvertible_divisorSheaf
  have := (hl'.nsmul r).isInvertible_divisorSheaf
  have hr0 : (r : ℚ) ≠ 0 := by positivity
  have hr0' : (r' : ℚ) ≠ 0 := by positivity
  rw [relativeCurveDegree, relativeCurveDegree, relativeCurveDegree,
    invertibleCurveDegree_divisorSheaf_add hC (X.residueField w) (i ≫ h.fiberToSpecResidueField w)
      (i ≫ h.fiberι w) (hl.nsmul r') (hl'.nsmul r) hF,
    invertibleCurveDegree_divisorSheaf_nsmul hC (X.residueField w) _ _ hl r',
    invertibleCurveDegree_divisorSheaf_nsmul hC (X.residueField w) _ _ hl' r]
  push_cast
  field_simp

/-- The degree of `D` on a curve `C` in a fibre is positive if $\mathcal{O}_V(rD)$ is ample: the
restriction of an ample invertible module to the fibre is ample, and its intersection number with
`C` is positive ([Stacks, Tag 0BEV]). -/
theorem relativeCurveDegree_pos {r : ℕ} (hr : 0 < r) (hC' : topologicalKrullDim C = 1)
    [SheafOfModules.IsInvertible V.presheaf V.ringCatSheaf.2 (divisorSheaf E)]
    (hE : Scheme.Modules.IsAmple V (divisorSheaf E)) : 0 < relativeCurveDegree h E r i hC := by
  rw [relativeCurveDegree_eq_intersectionNumber]
  have : IsAffineHom (h.fiberι w) := Stacks.AlgebraicGeometry.isAffineHom_fiberι h w
  have : CompactSpace (h.fiber w) := inferInstance
  have h1 := Scheme.Modules.isAmple_pullback_of_isAffineHom (h.fiberι w) (divisorSheaf E) hE
  have h2 := intersectionNumber_pos (X.residueField w) (h.fiberToSpecResidueField w) i 1
    (by exact_mod_cast hC')
    (fun _ ↦ (Scheme.Modules.pullback (h.fiberι w)).obj (divisorSheaf E)) fun _ ↦ h1
  have : (0 : ℚ) < r := by exact_mod_cast hr
  exact div_pos (by exact_mod_cast h2) this

end Degree

end AlgebraicGeometry
