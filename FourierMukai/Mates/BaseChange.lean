/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.BaseChange.Cube
import FourierMukai.Mates.BetaPasting
import FourierMukai.BaseChange.Inputs
import FourierMukai.BaseChange.TorIndependence
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedTensor
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.AssociativityGeneral
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedSheafHom
import StacksFrontier.CategoryTheory.Adjunction.PullbackInternalHomPushforward
import FourierMukai.Mates.Qcqs

/-!
# GL26 Lemmas 7.19, 7.20, 7.21 over algebraic spaces

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §7.2
(`sec:base_change_morphisms`), for `D_qc` of quasi-compact quasi-separated algebraic spaces: the
functors, adjunctions and pseudofunctoriality are those of `dqcPullPushData hZ h08F4 h08FA`
(`FourierMukai/Mates/Qcqs.lean`), the base change maps `θ_□`, `ξ_□`, `β_□` are those of
`FourierMukai/CategoricalPreliminaries/Mates/BaseChange.lean` (`PullPushData.theta`, `.xi`, `.beta`)
for it, and `f^×` is `Mates.upperTimes` (Stacks 0E55).

* **Lemma 7.19** (`lem:etale_presen_bc`, étale base change): `isIso_theta_of_isEtale`.
* **Lemma 7.20** (`lem:characterize_tor-independence`): (1) ⟺ (2)
  `isIso_theta_iff_isIso_upperTimesXi`;
  (3) ⟹ (1) `isIso_theta_of_torIndep`; (3) ⟹ (2) `isIso_upperTimesXi_of_torIndep`; (1) ⟹ (3) is
  `torIndep_of_isIso_theta_of_chartData` (`FourierMukai/Mates/EssentiallyDenseCharts.lean`).
* **Lemma 7.21** (`lem:tor-independence_and_beta_pasting`): `beta_vert_comp_qc`; (1), and (1) and
  (2) together, use Lemma 7.20, (1) ⟹ (3) and are `isPullback_and_torIndep_vert_comp` and
  `isPullback_and_torIndep_and_beta_vert_comp` (`FourierMukai/Mates/EssentiallyDenseCharts.lean`).
* **Remark 7.22 (2)** (`rem:hor_pasting_beta2`): `beta_horiz_comp_qc`, `β` is compatible with
  vertical pasting (Stacks 0E5E).

`isIso_theta_app_of_torIndep` and `isIso_theta_app_of_isFlat` are Stacks 08IR in the form of
GL26 §7.2 on `D(𝒪)`, objectwise on `D_qc`, without quasi-compactness of the spaces.

## Statements and their differences from GL26

* **Fibered squares.**  GL26 §7.2 fixes "a commutative square of quasi-compact and
  quasi-separated algebraic spaces"; Lemmas 7.19 and 7.20 are stated for it.  Lemma 7.19 and
  (3) ⟹ (1) of Lemma 7.20 fail for a commutative square that is not fibered (`X' = ∅`, `q = 𝟙`:
  `q` is étale and `X`, `Z'` are Tor independent over `Z`, but `θ_□ : Rp_* E ⟶ 0` is not
  invertible), and the paper's proof of (1) ⟹ (3) forms fibered cubes over the square.  (An
  invertible `θ_□` does not force the square to be fibered: `X' = ℙ¹_k` over
  `X = Z = Z' = Spec k`.)  Here "fibered" is a hypothesis:
  `IsPullback q'.hom p'.hom p.hom q.hom` in AxiomMath's category of algebraic spaces.  This
  reading is reported to the maintainer.
* **Tor independence** of the square `p : X → Z`, `q : Z' → Z` is AxiomMath's
  `TorIndependent X.2 Z'.2 Z.2 p.hom q.hom` (Stacks 08IP: the étale local rings at compatible
  geometric points are Tor independent), written `TorIndep p.hom q.hom`.
* **`D_qc`.**  All 2-cells are natural transformations of functors between the categories
  `D_qc(X) = (Dqc X.obj).FullSubcategory`, as in GL26.  Componentwise `θ_□` is the base change map
  of `D(𝒪)` (`PullPseudofunctor.Restriction.theta_app_hom`), which is AxiomMath's
  `smallEtaleDerivedModuleBaseChangeMap` (`BaseChange.theta_app_eq_baseChangeMap`); see
  `isIso_theta_of_forall_app`.
* **`β_□`** is description (1) of Lemma-Definition 7.15 (the right mate of `θ_□⁻¹`); by
  `PullPushData.betaLeftMate_eq_beta` it is also the composite (7.x) `eq:base_change_mate_formula`
  of
  Stacks 0E5D.
* Mathlib conventions as in `Prelim/BaseChangeMates.lean` (diagrammatic composition, `CommSq`
  orientation, explicit associators).

## Inputs (AxiomMath theorems only)

Stacks 08F4, 08FA (1) (`FourierMukai/AlgebraicSpace/DqcFunctors.lean`), 0E55
(AxiomMath's `isLeftAdjoint_quasicoherentDerivedPushforward`), the agreement of the two spellings of
0D6D (`BaseChange.CompIsoAgreeInput`), 08IR, "flat ⟹ Tor independent" and the symmetry of Tor
independence (`FourierMukai/BaseChange/TorIndependence.lean`).  That étale morphisms are flat is
AxiomMath's `isFlat_of_isEtale` (in the import closure).

## Non-vacuity

`FourierMukai/Mates/NonVacuity.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space RelativeFM.BaseChangeMates

namespace RelativeFM.Spaces.Mates

open RelativeFM.Spaces.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Tor independence** (Stacks 08IP) of `p : X ⟶ Z` and `q : Z' ⟶ Z`, i.e. of a square of
algebraic spaces with these two edges (GL26 §7.2): AxiomMath's `Space.TorIndependent`. -/
abbrev TorIndep {X Z' Z : AlgebraicSpaces B S hS} (p : X ⟶ Z) (q : Z' ⟶ Z) : Prop :=
  TorIndependent X.2 Z'.2 Z.2 p.hom q.hom

/-! ### Tor independent base change on `D(𝒪)`, objectwise on `D_qc` -/

section Objectwise

variable {X' X Z' Z : AlgebraicSpaces B S hS} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'}
  {q' : X' ⟶ X}

/-- The base change maps of the two spellings of the data of algebraic spaces
(`pullPseudofunctor`, `tensorPullPushData`) are the same natural transformation. -/
theorem theta_spelling (sq : CommSq p' q' q p) :
    (pullPseudofunctor B S hS).toPullPushData.theta sq =
      (tensorPullPushData B S hS).toPullPushData.theta sq := rfl

/-- **Stacks 08IR in the form of GL26 §7.2**: for a fibered square of algebraic spaces with `p`
quasi-compact and quasi-separated and `X`, `Z'` Tor independent over `Z`, the base change map
`θ_□ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` of `pullPushData B S hS` is invertible at every object of
`D_qc(X)`.  Inputs: 08IR and the agreement of the two spellings of 0D6D. -/
theorem isIso_theta_app_of_torIndep (h08IR : Tag08IRInput B S hS)
    (hA : CompIsoAgreeInput B S hS) (sq : IsPullback q' p' p q)
    (hqc : IsQuasiCompact B S hS p.hom) (hqs : IsQuasiSeparated B S hS p.hom)
    (hTor : TorIndep p q) (E : D B S hS X) (hE : Dqc X E) :
    IsIso (((tensorPullPushData B S hS).theta sq.toCommSq.flip).app E) :=
  (congrArg IsIso (theta_app_eq_baseChangeMap hA sq.toCommSq.flip sq.w E)).mpr
    (h08IR sq hqc hqs hTor E hE)

/-- **Flat base change in the form of GL26 §7.2**: as `isIso_theta_app_of_torIndep`, for `q`
flat (in particular étale).  Inputs: 08IR, 0D6D, "flat ⟹ Tor independent" and its symmetry. -/
theorem isIso_theta_app_of_isFlat (h08IR : Tag08IRInput B S hS) (hA : CompIsoAgreeInput B S hS)
    (hTF : TorIndependentOfFlatInput B S hS) (hTS : TorIndependentSymmInput B S hS)
    (sq : IsPullback q' p' p q) (hqc : IsQuasiCompact B S hS p.hom)
    (hqs : IsQuasiSeparated B S hS p.hom) (hfl : IsFlat B S hS q.hom) (E : D B S hS X)
    (hE : Dqc X E) : IsIso (((tensorPullPushData B S hS).theta sq.toCommSq.flip).app E) :=
  isIso_theta_app_of_torIndep h08IR hA sq hqc hqs (hTS (hTF q p hfl)) E hE

end Objectwise

/-! ### The base change maps of `D_qc` on quasi-compact quasi-separated spaces -/

variable {hZ : B.Contains (⊤_ Scheme.{u})}

section Square

variable {X' X Z' Z : Sp B S hS hZ} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-- The commutative square of `Sp`, in the orientation of `PullPushData` (`p' ≫ q = q' ≫ p`),
under a fibered square of algebraic spaces. -/
lemma commSq_of_isPullback (sq : IsPullback q'.hom p'.hom p.hom q.hom) : CommSq p' q' q p :=
  ⟨ObjectProperty.hom_ext _ sq.w.symm⟩

/-- **`θ_□` on `D_qc` is invertible as soon as `θ_□` on `D(𝒪)` is invertible at the objects of
`D_qc`**: for a commutative square of `Sp`, the base change map `θ_□ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` of
functors `D_qc(X) ⥤ D_qc(Z')` (GL26 Lemma-Definition 7.13, for `dqcPullPushData`) is componentwise
the base change map of `D(𝒪)` (`PullPseudofunctor.Restriction.theta_app_hom`), which is AxiomMath's
`smallEtaleDerivedModuleBaseChangeMap` (`BaseChange.theta_app_eq_baseChangeMap`).  (The two
spellings of `θ_□` on `D(𝒪)` are compared as natural transformations, `theta_spelling`; comparing
components makes the kernel unfold AxiomMath's derived functors.) -/
theorem isIso_theta_of_forall_app (sq : CommSq p' q' q p)
    (h : ∀ E : D B S hS X.obj, Dqc X.obj E → IsIso (((tensorPullPushData B S hS).theta
      (PullPseudofunctor.Restriction.commSq_hom sq)).app E)) :
    IsIso ((dqcPullPushData hZ).theta sq) :=
  ((dqcRestriction hZ).isIso_theta_iff sq).2
    fun (E : (pullPseudofunctor B S hS).obj X.obj)
      (hE : (dqcRestriction hZ).prop X.obj E) =>
      (congrArg (fun t => IsIso (NatTrans.app t E))
        (theta_spelling (PullPseudofunctor.Restriction.commSq_hom sq))).mpr (h E hE)

/-- **Lemma 7.20, (3) ⟹ (1)** (`lem:characterize_tor-independence`; Stacks 08IR): for a fibered
square of quasi-compact quasi-separated algebraic spaces that is Tor independent, the `^*`-`_*`
base change map `θ_□ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` of functors `D_qc(X) ⥤ D_qc(Z')` is an
isomorphism.  Inputs: 08F4, 08FA (1), 08IR, 0D6D. -/
theorem isIso_theta_of_torIndep (h08IR : Tag08IRInput B S hS) (hA : CompIsoAgreeInput B S hS)
    (sq : IsPullback q'.hom p'.hom p.hom q.hom) (hTor : TorIndep p.hom q.hom) :
    IsIso ((dqcPullPushData hZ).theta (commSq_of_isPullback sq)) :=
  isIso_theta_of_forall_app _ fun E hE =>
    (congrArg IsIso (theta_app_eq_baseChangeMap hA _ sq.w E)).mpr
      (h08IR sq (isQcqsHom p).qc (isQcqsHom p).qs hTor E hE)

/-- **Lemma 7.19** (`lem:etale_presen_bc`, étale base change): for a fibered square of
quasi-compact quasi-separated algebraic spaces with `q` étale, the `^*`-`_*` base change map
`θ_□ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` of functors `D_qc(X) ⥤ D_qc(Z')` is an isomorphism.

GL26's proof: `q` étale is flat (AxiomMath's `isFlat_of_isEtale`), so the fibered square is
tor-independent by Lemma 6.10 (`lem:fm_cube_locally_finite_tor_dimension`, first claim: a fibered
square with a flat leg; AxiomMath's `torIndependent_of_isFlat_left` and the symmetry of Tor
independence), and `θ_□` is invertible by Stacks 08IR.  The same holds for `q` flat
(`isIso_theta_of_isFlat`).  Inputs: 08F4, 08FA (1), 08IR, 0D6D, "flat ⟹ Tor independent" and its
symmetry. -/
theorem isIso_theta_of_isEtale (h08IR : Tag08IRInput B S hS) (hA : CompIsoAgreeInput B S hS)
    (hTF : TorIndependentOfFlatInput B S hS) (hTS : TorIndependentSymmInput B S hS)
    (sq : IsPullback q'.hom p'.hom p.hom q.hom) (hq : IsEtale B S hS q.hom.hom) :
    IsIso ((dqcPullPushData hZ).theta (commSq_of_isPullback sq)) :=
  isIso_theta_of_torIndep h08IR hA sq
    (hTS (hTF q.hom p.hom (isFlat_of_isEtale B S hS hq)))

/-- Flat base change on `D_qc` (the case `q` flat of Stacks 08IR; Lemma 7.19 is the case `q`
étale). -/
theorem isIso_theta_of_isFlat (h08IR : Tag08IRInput B S hS) (hA : CompIsoAgreeInput B S hS)
    (hTF : TorIndependentOfFlatInput B S hS) (hTS : TorIndependentSymmInput B S hS)
    (sq : IsPullback q'.hom p'.hom p.hom q.hom) (hq : IsFlat B S hS q.hom.hom) :
    IsIso ((dqcPullPushData hZ).theta (commSq_of_isPullback sq)) :=
  isIso_theta_of_torIndep h08IR hA sq (hTS (hTF q.hom p.hom hq))

/-- **Lemma 7.20, (1) ⟺ (2)** (`lem:characterize_tor-independence`): for a commutative square of
quasi-compact quasi-separated algebraic spaces, the `^*`-`_*` base change map
`θ_□ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` is an isomorphism if and only if the `_*`-`^×` base change map
`ξ_□ : Rq'_* (p')^× ⟶ p^× Rq_*` (Definition 7.14, the right conjugate of `θ_□`, with
`Rp_* ⊣ p^×` of Stacks 0E55) is.  This is Lemma 7.11 (1); no fibered or Tor hypothesis.
Inputs: 08F4, 08FA (1), 0E55. -/
@[paper GL26 "lem:characterize_tor-independence" "(1) ⇔ (2) for any commutative square"]
theorem isIso_theta_iff_isIso_upperTimesXi (sq : CommSq p' q' q p) :
    IsIso ((dqcPullPushData hZ).theta sq) ↔
      IsIso ((dqcPullPushData hZ).xi sq (upperTimesAdj p)
        (upperTimesAdj p')) :=
  ⟨fun h => @PullPushData.isIso_xi _ _ (dqcPullPushData hZ) _ _ _ _ _ _ _ _ _ _ sq _ _
      h,
    fun h => @PullPushData.isIso_theta_of_isIso_xi _ _ (dqcPullPushData hZ) _ _ _ _ _ _
        _ _
      _ _ sq _ _ h⟩

/-- **Lemma 7.20, (3) ⟹ (2)** (`lem:characterize_tor-independence`): for a fibered, Tor
independent square of quasi-compact quasi-separated algebraic spaces, the `_*`-`^×` base change
map `ξ_□ : Rq'_* (p')^× ⟶ p^× Rq_*` is an isomorphism. -/
theorem isIso_upperTimesXi_of_torIndep (h08IR : Tag08IRInput B S hS) (hA : CompIsoAgreeInput B S hS)
    (sq : IsPullback q'.hom p'.hom p.hom q.hom) (hTor : TorIndep p.hom q.hom) :
    IsIso ((dqcPullPushData hZ).xi (commSq_of_isPullback sq)
      (upperTimesAdj p) (upperTimesAdj p')) :=
  (isIso_theta_iff_isIso_upperTimesXi _).1
    (isIso_theta_of_torIndep h08IR hA sq hTor)

end Square

/-! ### Lemma 7.21: horizontal pasting -/

section Pasting

variable {X'' X' X Y'' Y' Y : Sp B S hS hZ} {g' : X'' ⟶ X'} {g : X' ⟶ X} {h' : Y'' ⟶ Y'}
  {h : Y' ⟶ Y} {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y}

/-- **Lemma 7.21 (2)** (`lem:upper_star_upper_cross_pastes_horizontally`), for commutative
squares of quasi-compact quasi-separated algebraic spaces with invertible `^*`-`_*` base change
maps: the `^*`-`^×` base change map `β_rect : L(g' ≫ g)^* f^× ⟶ (f'')^× L(h' ≫ h)^*` of the outer
rectangle is, under `L(g' ≫ g)^* ≅ L(g')^* Lg^*` and `L(h' ≫ h)^* ≅ L(h')^* Lh^*`, the composite
`(β_l Lh^*) ∘ (L(g')^* β_r)` (GL26 `eq:upper_star_upper_cross_hor_paste`).  The hypotheses hold for
fibered Tor independent squares (`isPullback_and_torIndep_and_beta_vert_comp`).  This is also
**Remark 7.22 (1)** (`rem:hor_pasting_beta1`): the compatibility of Stacks 0E5F, proved here by the
mates of the paper's first proof.

Source statement (Remark 7.22 (1)): \Cref{lem:upper_star_upper_cross_pastes_horizontally} is the
compatibility proven in
\cite[\href{https://stacks.math.columbia.edu/tag/0E5F}{Tag 0E5F}]{StacksProject}, whose proof
strategy is our second proof. The proof above makes explicit the mate operations
entering the construction, building each subsequent pair of mates upon the previous one. -/
@[paper GL26 "lem:upper_star_upper_cross_pastes_horizontally" "for squares with invertible θ",
  paper GL26 "rem:hor_pasting_beta1" "(Lemma 7.21 (2): Stacks 0E5F)"]
theorem beta_vert_comp_qc (sl : CommSq f'' g' h' f') (sr : CommSq f' g h f)
    [IsIso ((dqcPullPushData hZ).theta sl)] [IsIso ((dqcPullPushData hZ).theta sr)]
    [IsIso ((dqcPullPushData hZ).theta (sl.vert_comp sr))] :
    (dqcPullPushData hZ).beta (sl.vert_comp sr) (upperTimesAdj f)
        (upperTimesAdj f'') =
      whiskerLeft (upperTimes f) ((dqcPullPushData hZ).pullComp g' g).hom ≫
        (Functor.associator _ _ _).inv ≫
        whiskerRight ((dqcPullPushData hZ).beta sr (upperTimesAdj f)
          (upperTimesAdj f')) ((dqcPullPushData hZ).pull g') ≫
        (Functor.associator _ _ _).hom ≫
        whiskerLeft ((dqcPullPushData hZ).pull h)
          ((dqcPullPushData hZ).beta sl (upperTimesAdj f')
            (upperTimesAdj f'')) ≫
        (Functor.associator _ _ _).inv ≫
        whiskerRight ((dqcPullPushData hZ).pullComp h' h).inv
          (upperTimes f'') :=
  (dqcPullPushData hZ).beta_vert_comp sl sr _ _ _

end Pasting

/-! ### Pasting in the `p`-direction (GL26's vertical pasting) -/

section PushPasting

variable {X₁' X₁ Z₁' Z₁ Z₂' Z₂ : Sp B S hS hZ} {p'₁ : X₁' ⟶ Z₁'} {q'₁ : X₁' ⟶ X₁}
  {q₁ : Z₁' ⟶ Z₁} {p₁ : X₁ ⟶ Z₁} {p'₂ : Z₁' ⟶ Z₂'} {q₂ : Z₂' ⟶ Z₂} {p₂ : Z₁ ⟶ Z₂}

/-- **Remark 7.22 (2)** (`rem:hor_pasting_beta2`).  For two commutative squares of quasi-compact
quasi-separated algebraic spaces with invertible `^*`-`_*` base change maps `θ_s`, `θ_t`,
`θ_{s ⊞ t}`, pasted along the direction of `Rp_*` (GL26's vertical pasting), the `^*`-`^×` base
change morphism on `D_qc` of the composite is, under `(p₁ ≫ p₂)^× ≅ p₁^× p₂^×` and
`(p'₁ ≫ p'₂)^× ≅ (p'₁)^× (p'₂)^×` (the conjugates of `R(p₁ ≫ p₂)_* ≅ Rp₂_* Rp₁_*` and
`R(p'₁ ≫ p'₂)_* ≅ Rp'₂_* Rp'₁_*` for the adjunctions `Rf_* ⊣ f^×`), the pasting
`((p'₁)^× β_t) ∘ (β_s p₂^×)`: Stacks 0E5E.  The instance on `D_qc` of
`PullPushData.beta_horiz_comp`.

Source statement: The analogous statement to \Cref{lem:upper_star_upper_cross_pastes_horizontally}
for vertical pasting of fibered squares holds
\cite[\href{https://stacks.math.columbia.edu/tag/0E5E}{Tag 0E5E}]{StacksProject}. -/
@[paper GL26 "rem:hor_pasting_beta2"]
theorem beta_horiz_comp_qc (s : CommSq p'₁ q'₁ q₁ p₁) (t : CommSq p'₂ q₁ q₂ p₂)
    [IsIso ((dqcPullPushData hZ).theta s)] [IsIso ((dqcPullPushData hZ).theta t)]
    [IsIso ((dqcPullPushData hZ).theta (s.horiz_comp t))] :
    (dqcPullPushData hZ).beta (s.horiz_comp t) (upperTimesAdj (p₁ ≫ p₂))
        (upperTimesAdj (p'₁ ≫ p'₂)) =
      whiskerRight (conjugateIsoEquiv ((upperTimesAdj p₁).comp (upperTimesAdj p₂))
          (upperTimesAdj (p₁ ≫ p₂)) ((dqcPullPushData hZ).pushComp p₁ p₂)).inv
          ((dqcPullPushData hZ).pull q'₁) ≫
        TwoSquare.hComp ((dqcPullPushData hZ).beta t (upperTimesAdj p₂) (upperTimesAdj p'₂))
          ((dqcPullPushData hZ).beta s (upperTimesAdj p₁) (upperTimesAdj p'₁)) ≫
          whiskerLeft ((dqcPullPushData hZ).pull q₂)
            (conjugateIsoEquiv ((upperTimesAdj p'₁).comp (upperTimesAdj p'₂))
              (upperTimesAdj (p'₁ ≫ p'₂)) ((dqcPullPushData hZ).pushComp p'₁ p'₂)).hom :=
  (dqcPullPushData hZ).beta_horiz_comp s t _ _ _ _ _ _

end PushPasting

end RelativeFM.Spaces.Mates
