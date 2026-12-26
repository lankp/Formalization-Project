# [Lan26g], *Germwise singular Fourier–Mukai partnerships*: the results of the introduction

For each numbered result of Section 1: the printed statement, the Lean statement as it stands in
`Preprints/Full/Lan26g.lean`, and what its hypotheses and notions mean.  The [first page](README.md) of
this folder says how such a statement is read, and explains the notions that all preprints share.
$S'$ is the printed $S$.

## Singularity categories and germs

* `Dsg X`: $D_{\operatorname{sg}}(X)=D^b_{\operatorname{coh}}(X)/\operatorname{Perf}(X)$, the Verdier
  quotient (Tag 05RI) by the perfect objects of $D^b_{\operatorname{coh}}(X)$.
* `IsFullyFaithfulOnDsg F`, `IsEquivalenceOnDsg F`: $F$ preserves $D^b_{\operatorname{coh}}$, and there
  is a functor on the singularity categories that commutes with $F$ and the quotient functors, up to
  isomorphism, and is fully faithful, respectively an equivalence.  Such a functor is unique up to
  isomorphism (Tag 05RJ).  For $F=\Phi_E$ it is $\Phi_E^{\operatorname{sg}}$.
* `EtaleGerm S' p`: an étale morphism $s\colon U\to S'$ from a scheme with a point $u$ over $p$;
  `s.localHom` is $\operatorname{Spec}(\mathcal O_{U,u})\to U\to S'$.
* `fullyFaithfulLocus f₁ f₂ E`, `equivalenceLocus f₁ f₂ E`: $\operatorname{fm}_{\operatorname{sg}}(E)$
  and $\operatorname{FM}_{\operatorname{sg}}(E)$: the points $p$ that have an étale germ for which
  $\Phi_{E_t}^{\operatorname{sg}}$ is fully faithful, respectively an equivalence; here $t$ is
  `s.localHom`, $E_t$ is `baseChangeKernel f₁ f₂ t E` and $\Phi_{E_t}$ is `fibreTransform f₁ f₂ t E`.

## Example 1.2

> Suppose $S$ is a nonregular Noetherian scheme.  Let $\mathcal E$ be a vector bundle on $S$ of positive
> rank.  Set $Y_1=Y_2=\mathbf P_S(\mathcal E)$ and $E$ to be the zero object.  Since every fiber of
> $\mathbf P_S(\mathcal E)\to S$ is regular, the base change of $\Phi_E^{\operatorname{sg}}$ to each
> fiber is an equivalence between trivial categories.  However, $\mathbf P_S(\mathcal E)$ is not
> regular, so $\Phi_E^{\operatorname{sg}}$ itself is not an equivalence.  See Example 8.5 for the same
> phenomenon with a nonzero kernel.

```lean
theorem example_1_2 (T : BigFppfOver B S hS)
    [AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    (hT : ¬ AlgebraicGeometry.IsRegular ((BigFppfOver.toScheme B S hS).obj T))
    (ℰ : ((BigFppfOver.toScheme B S hS).obj T).Modules)
    [SheafOfModules.IsFiniteLocallyFree.{u, u, u} ℰ] (hℰ : ∀ y, ℰ.fiberRank y ≠ 0)
    (E : D B S hS (pullback (projectiveBundleHom T ℰ) (projectiveBundleHom T ℰ)))
    (hE : IsZero E) :
    let f := projectiveBundleHom T ℰ
    ¬ IsRegularSpace (Space.yonedaSpace B S hS (projectiveBundleObject T ℰ)) ∧
      (∃ G : Dsg (Space.yonedaSpace B S hS (projectiveBundleObject T ℰ)) ⥤
          Dsg (Space.yonedaSpace B S hS (projectiveBundleObject T ℰ)),
        IsInducedOnDsg (transformOver f f E) G ∧ ¬ G.IsEquivalence) ∧
      ∀ y : (BigFppfOver.toScheme B S hS).obj T,
        IsRegularSpace (pullback f (FourierMukai.AlgebraicSpace.residueFieldHom T y)) ∧
          (∀ A : Dsg (pullback f (FourierMukai.AlgebraicSpace.residueFieldHom T y)), IsZero A) ∧
          IsEquivalenceOnDsg (FourierMukai.IntegralTransform.fibreTransform f f
            (FourierMukai.AlgebraicSpace.residueFieldHom T y) E)
```

* `T`, `hT`: the printed $S$, a Noetherian scheme that is not regular (Tag 02IS).
* `ℰ`, `hℰ`: a finite locally free $\mathcal O_T$-module; `fiberRank y` is the dimension of
  $\mathcal E\otimes\kappa(y)$, which is not zero at any point $y$.  The rank may vary.
* `projectiveBundleHom T ℰ`: the projection $\mathbf P_T(\mathcal E)\to T$ (Tag 01OB);
  `projectiveBundleObject T ℰ` is $\mathbf P_T(\mathcal E)$.
* `hE`: $E$ is a zero object of $D(\mathbf P_T(\mathcal E)\times_T\mathbf P_T(\mathcal E))$.
* The first two claims: $\mathbf P_T(\mathcal E)$ is not regular, and the functor
  $\Phi_E^{\operatorname{sg}}$ (`IsInducedOnDsg`: the functor induced by $\Phi_E$) is not an
  equivalence.
* The last claim, for every point $y$ of $T$, with `residueFieldHom T y` the morphism
  $\operatorname{Spec}(\kappa(y))\to T$: the fibre $\mathbf P_T(\mathcal E)_y$ is regular, all objects of
  $D_{\operatorname{sg}}(\mathbf P_T(\mathcal E)_y)$ are zero, and the base change of
  $\Phi_E^{\operatorname{sg}}$ is an equivalence.

## Example 1.3 (`ex:kollar`)

> Kollár constructs a projective curve over a field of positive characteristic which is regular.
> However, the curve is singular after a purely inseparable field extension [Kol11, Remark 16].
> Hence, its singularity category is trivial, whereas that of its base change is not.  See Remark 5.4.

```lean
theorem ex_kollar :
    ∃ (p : ℕ) (_ : Fact p.Prime) (k : Type u) (_ : Field k) (_ : CharP k p) (C : Scheme.{u})
      (c : C ⟶ Spec (.of k)) (_ : IsProper c) (L : Type u) (_ : Field L) (_ : Algebra k L)
      (_ : Module.Finite k L),
      (IsProjectiveMorphism c ∧ IsIntegral C ∧ topologicalKrullDim C = 1 ∧
        AlgebraicGeometry.IsRegular C) ∧
      (IsPurelyInseparable k L ∧ ¬ AlgebraicGeometry.IsRegular
        (pullback c (Spec.map (CommRingCat.ofHom (algebraMap k L))))) ∧
      ∀ {B : BigFppfSite.{u}} {S : Scheme.{u}} (hS : B.Contains S)
        (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S),
        (∀ A : Dsg (Space.yonedaSpace B S hS (overFieldObject hS hk σ c)), IsZero A) ∧
          ¬ ∀ A : Dsg (pullback (overFieldHom hS hk σ c)
            (FourierMukai.AlgebraicSpace.extensionHom hk σ L)), IsZero A
```

* `C`, `c`: a scheme over a field $k$ of characteristic $p>0$, projective, that is, closed in some
  $\mathbf P^n_k$ (Tag 01W8), integral, of dimension one, and regular.
* `L`: a finite purely inseparable extension of $k$ such that $C_L=C\times_k\operatorname{Spec}(L)$ is not
  regular.
* The last claim: all objects of $D_{\operatorname{sg}}(C)$ are zero, and not all objects of
  $D_{\operatorname{sg}}(C_L)$ are.  It holds in every site that contains $\operatorname{Spec}(k)$;
  `overFieldObject` and `overFieldHom` are $C$ and its structure morphism in the site.

## The hypotheses of Theorem 1.5 and Propositions 1.6 and 1.8

```lean
variable {hZ : B.Contains (⊤_ Scheme.{u})} {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
  (hqc : IsQuasiCompactSpace B S hS S'.1) (hqs : IsAbsolutelyQuasiSeparated B S hS hZ S'.1)
  (hqe : IsQuasiExcellentSpace S') (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
  (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
  (E : D B S hS (pullback f₁ f₂)) (hE : DbCoh _ E) (hE₁ : IsRelPerfOverFst f₁ f₂ E)
  (hE₂ : IsRelPerfOverSnd f₁ f₂ E)
  {P : D B S hS Y₂ ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
  (adjP : (Dqc (pullback f₁ f₂)).ι ⋙ push (pullback.snd f₁ f₂) ⊣ P)
  {H : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
  (adjH : (Dqc (pullback f₁ f₂)).ι ⋙ (tensor (pullback f₁ f₂)).flip.obj E ⊣ H)
  (hR₁ : IsRelPerfOverFst f₁ f₂ (H.obj (P.obj (structureObj Y₂)).obj).obj)
  (hR₂ : IsRelPerfOverSnd f₁ f₂ (H.obj (P.obj (structureObj Y₂)).obj).obj)
```

* `hqc`, `hqs`, `hqe`: $S'$ is quasi-compact (Tag 03E3), quasi-separated (Tag 03BS) and
  quasi-excellent: it has a surjective étale morphism from a quasi-excellent scheme (Tag 0HA7).
* `hf₁` … `hfl₂`: $f_i\colon Y_i\to S'$ is proper and flat.  $Y_1$ and $Y_2$ are then Noetherian.
* `hE`, `hE₁`, `hE₂`: $E\in D^b_{\operatorname{coh}}(Y_1\times_{S'}Y_2)$ is relatively perfect over
  $Y_1$ and over $Y_2$: $E\otimes^{\mathbf L}\mathbf Lp_i^*A$ lies in $D^b_{\operatorname{qc}}$ for
  every $A\in D^b_{\operatorname{qc}}(Y_i)$.
* `P`, `adjP`: a functor $D(Y_2)\to D_{\operatorname{qc}}(Y_1\times_{S'}Y_2)$ right adjoint to
  $\mathbf R(p_2)_*$ on $D_{\operatorname{qc}}(Y_1\times_{S'}Y_2)$; on $D_{\operatorname{qc}}(Y_2)$ it is
  $p_2^!$, as $p_2$ is proper.
* `H`, `adjH`: likewise a right adjoint of $-\otimes^{\mathbf L}E$ on
  $D_{\operatorname{qc}}(Y_1\times_{S'}Y_2)$, that is, the internal Hom of $D_{\operatorname{qc}}$, the printed
  $\mathbf R\mathcal Hom(E,-)$.
* `hR₁`, `hR₂`: $\mathbf R\mathcal Hom(E,p_2^!\mathcal O_{Y_2})$ is relatively perfect over $Y_1$ and
  over $Y_2$.

A right adjoint is unique up to isomorphism, and the statements hold for any choice of `P` and `H`.

## Theorem 1.5 (`introthm:openness_singular_fm`)

> Let $S$ be a quasi-compact quasi-separated quasi-excellent algebraic space.  Suppose
> $f_i\colon Y_i\to S$ are proper flat morphisms of Noetherian algebraic spaces for $i\in\{1,2\}$.
> Denote by $p_i\colon Y_1\times_S Y_2\to Y_i$ the canonical projections.  If
> $E\in D^b_{\operatorname{coh}}(Y_1\times_S Y_2)$ is such that both $E$ and
> $\mathbf R\mathcal Hom(E,p_2^!\mathcal O_{Y_2})$ are relatively perfect over each $Y_i$, then
> $\operatorname{fm}_{\operatorname{sg}}(E)$ and $\operatorname{FM}_{\operatorname{sg}}(E)$ are open
> subsets.

```lean
theorem introthm_openness_singular_fm :
    IsOpen (fullyFaithfulLocus f₁ f₂ E) ∧ IsOpen (equivalenceLocus f₁ f₂ E)
```

`IsOpen` is openness in $|S'|$.

## Proposition 1.6 (`introprop:germwise_criteria`)

> Assume the hypotheses of Theorem 1.5.  The following are equivalent: (1)
> $\Phi_E^{\operatorname{sg}}$ is fully faithful (resp. an equivalence); (2)
> $\Phi_E^{\operatorname{sg}}$ is fully faithful (resp. an equivalence) at all $p\in|S|$; (3)
> $\Phi_E^{\operatorname{sg}}$ is fully faithful (resp. an equivalence) at all closed points
> $p\in|S|$.

```lean
theorem introprop_germwise_criteria :
    [IsFullyFaithfulOnDsg (transformOver f₁ f₂ E),
        ∀ p : Pts S', p ∈ fullyFaithfulLocus f₁ f₂ E,
        ∀ p : Pts S', IsClosedPt p → p ∈ fullyFaithfulLocus f₁ f₂ E].TFAE ∧
      [IsEquivalenceOnDsg (transformOver f₁ f₂ E),
        ∀ p : Pts S', p ∈ equivalenceLocus f₁ f₂ E,
        ∀ p : Pts S', IsClosedPt p → p ∈ equivalenceLocus f₁ f₂ E].TFAE
```

* `[a, b, c].TFAE`: the three statements are equivalent.  The first list is the statement for "fully
  faithful", the second the one for "an equivalence".
* "At $p$" is, as in Definition 1.4, membership of $p$ in the locus.

## Corollary 1.7 (`introcor:criteria`)

> Assume the hypotheses of Theorem 1.5 with $S=\operatorname{Spec}(k)$ for a field $k$.  The following
> are equivalent: (1) $\Phi_E^{\operatorname{sg}}$ is fully faithful (resp. an equivalence); (2)
> $\Phi_{E_L}^{\operatorname{sg}}$ is fully faithful (resp. an equivalence) for all finite separable
> field extensions $L/k$; (3) $\Phi_{E_L}^{\operatorname{sg}}$ is fully faithful (resp. an equivalence)
> for some finite separable field extension $L/k$.

```lean
theorem introcor_criteria :
    [IsFullyFaithfulOnDsg (transformOver f₁ f₂ E),
        ∀ (L : Type u) [Field L] [Algebra k L] [Module.Finite k L] [Algebra.IsSeparable k L],
          IsFullyFaithfulOnDsg (FourierMukai.IntegralTransform.fibreTransform f₁ f₂
            (FourierMukai.AlgebraicSpace.extensionHom hk σ L) E),
        ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : Module.Finite k L)
          (_ : Algebra.IsSeparable k L),
          IsFullyFaithfulOnDsg (FourierMukai.IntegralTransform.fibreTransform f₁ f₂
            (FourierMukai.AlgebraicSpace.extensionHom hk σ L) E)].TFAE ∧
      [IsEquivalenceOnDsg (transformOver f₁ f₂ E),
        ∀ (L : Type u) [Field L] [Algebra k L] [Module.Finite k L] [Algebra.IsSeparable k L],
          IsEquivalenceOnDsg (FourierMukai.IntegralTransform.fibreTransform f₁ f₂
            (FourierMukai.AlgebraicSpace.extensionHom hk σ L) E),
        ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : Module.Finite k L)
          (_ : Algebra.IsSeparable k L),
          IsEquivalenceOnDsg (FourierMukai.IntegralTransform.fibreTransform f₁ f₂
            (FourierMukai.AlgebraicSpace.extensionHom hk σ L) E)].TFAE
```

* The hypotheses are those above for $S'=\operatorname{Spec}(k)$ (`fieldSpace hS hk σ`), without `hqc`,
  `hqs` and `hqe`, which hold for a field.
* `extensionHom hk σ L`: the morphism $\operatorname{Spec}(L)\to\operatorname{Spec}(k)$;
  `fibreTransform` along it is $\Phi_{E_L}$.
* `Module.Finite k L`, `Algebra.IsSeparable k L`: $L/k$ is finite and separable.  The fields $L$ are
  in the universe of $k$; every finite extension of $k$ is isomorphic to such a one.

## Proposition 1.8 (`introprop:base_change`)

> Assume the hypotheses of Theorem 1.5.  For any étale morphism $t\colon S'\to S$ of Noetherian
> algebraic spaces,
> $|t|^{-1}(\operatorname{fm}_{\operatorname{sg}}(E))=\operatorname{fm}_{\operatorname{sg}}(E_t)$ and
> $|t|^{-1}(\operatorname{FM}_{\operatorname{sg}}(E))=\operatorname{FM}_{\operatorname{sg}}(E_t)$.

```lean
theorem introprop_base_change {T : AlgebraicSpaces B S hS}
    (hT : IsNoetherianSpace hZ T) (t : T ⟶ S') (ht : IsEtale B S hS t.hom) :
    ptsMap t ⁻¹' fullyFaithfulLocus f₁ f₂ E = fullyFaithfulLocus (pullback.snd f₁ t)
        (pullback.snd f₂ t) (FourierMukai.IntegralTransform.baseChangeKernel f₁ f₂ t E) ∧
      ptsMap t ⁻¹' equivalenceLocus f₁ f₂ E = equivalenceLocus (pullback.snd f₁ t)
        (pullback.snd f₂ t) (FourierMukai.IntegralTransform.baseChangeKernel f₁ f₂ t E)
```

* $t\colon T\to S'$ is the printed $t\colon S'\to S$.
* The loci on the right are those of $E_t$ over $T$, for the base changes
  $Y_i\times_{S'}T\to T$ of $f_i$ (`pullback.snd fᵢ t`).

## Proposition 1.9 (`prop:ideal_sheaf_diagonal`)

> Let $f\colon Y\to S$ be a proper flat morphism of Noetherian algebraic spaces where $S$ is regular.
> Denote by $\Delta_f\colon Y\to Y\times_S Y$ the diagonal morphism of $f$ with associated ideal sheaf
> $\mathcal I_{\Delta_f}\subseteq\mathcal O_{Y\times_S Y}$.  Then $\Phi_{\mathcal I_{\Delta_f}}$
> induces an autoequivalence on $D_{\operatorname{sg}}(Y)$.

```lean
theorem prop_ideal_sheaf_diagonal (hS' : IsNoetherianSpace hZ S') (hreg : IsRegularSpace S')
    (f : Y ⟶ S') (hf : IsProperHom f) (hfl : IsFlatHom f) :
    IsEquivalenceOnDsg (transformOver f f (idealSheaf f))
```

* `IsRegularSpace S'`: $S'$ has a surjective étale morphism from a regular scheme (Tags 03E6, 02IS).
* `idealSheaf f`: the kernel of $\mathcal O_{Y\times_{S'}Y}\to(\Delta_f)_*\mathcal O_Y$, in degree zero.

## Proposition 1.10 (`introprop:explicit_loci_diagonal`)

> Let $S$ be a quasi-compact quasi-separated quasi-excellent algebraic space.  Suppose
> $f\colon Y\to S$ is a proper Gorenstein morphism of algebraic spaces such that the canonical morphism
> $\mathcal O_S\to\mathbf Rf_*\mathcal O_Y$ is an isomorphism.  Denote by $\mathcal I_{\Delta_f}$ the
> ideal sheaf of the diagonal $\Delta_f\colon Y\to Y\times_S Y$.  Then
> $\operatorname{fm}_{\operatorname{sg}}(\mathcal I_{\Delta_f})
> =\operatorname{FM}_{\operatorname{sg}}(\mathcal I_{\Delta_f})=\operatorname{reg}(S)$.

```lean
theorem introprop_explicit_loci_diagonal (hqc : IsQuasiCompactSpace B S hS S'.1)
    (hqs : IsAbsolutelyQuasiSeparated B S hS hZ S'.1) (hqe : IsQuasiExcellentSpace S')
    (f : Y ⟶ S') (hf : IsProperHom f) (hg : IsGorensteinHom f) (hu : IsIso (structureUnit f)) :
    fullyFaithfulLocus f f (idealSheaf f) = FourierMukai.AlgebraicSpace.regularLocus S' ∧
      equivalenceLocus f f (idealSheaf f) = FourierMukai.AlgebraicSpace.regularLocus S'
```

* `IsGorensteinHom f`: $f$ is flat with Gorenstein fibres (Tag 0E14).
* `structureUnit f`: the canonical morphism $\mathcal O_{S'}\to\mathbf Rf_*\mathcal O_Y$, the unit of
  $\mathbf Lf^*\dashv\mathbf Rf_*$ at $\mathcal O_{S'}$ followed by
  $\mathbf Lf^*\mathcal O_{S'}\cong\mathcal O_Y$.
* `regularLocus S'`: $\operatorname{reg}(S')$, the points at which $S'$ is regular: the local rings of
  the étale charts above them are regular (Tag 0AH9).

## Corollary 1.11 (`cor:autoequivalence_detects_regularity`)

> Let $S$ be a quasi-compact quasi-separated quasi-excellent algebraic space.  Then the following are
> equivalent: (1) $S$ is regular; (2) there exists $f\colon Y\to S$ as in Proposition 1.10 such that
> $\Phi_{\mathcal I_{\Delta_f}}^{\operatorname{sg}}$ is an autoequivalence.

```lean
theorem cor_autoequivalence_detects_regularity (hqc : IsQuasiCompactSpace B S hS S'.1)
    (hqs : IsAbsolutelyQuasiSeparated B S hS hZ S'.1) (hqe : IsQuasiExcellentSpace S') :
    IsRegularSpace S' ↔ ∃ (Y : AlgebraicSpaces B S hS) (f : Y ⟶ S'),
      IsProperHom f ∧ IsGorensteinHom f ∧ IsIso (structureUnit f) ∧
        IsEquivalenceOnDsg (transformOver f f (idealSheaf f))
```

Condition (2) lists the hypotheses of Proposition 1.10 on $f$: proper, Gorenstein, and
$\mathcal O_{S'}\to\mathbf Rf_*\mathcal O_Y$ an isomorphism.
