/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.InternalHom.Coherence
public import FourierMukai.Reflexivity.Basic
public import FourierMukai.Reflexivity.CanonicalMorphism
public import FourierMukai.Reflexivity.EtaleLocal
public import StacksFrontier.AlgebraicGeometry.Spaces.AffineChartDerivedSections
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteTypeChartSections
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackSheafHomMapEtaleIso
public import StacksFrontier.Homology.DerivedCategory.IsZero

/-!
# GL26 Lemma 8.3: derived reflexivity and étale presentations

Guisado Villalgordo–Lank (GL26), **Lemma 8.3** (`lem:derived_reflexive_by_covers`): for `X`
Noetherian and `E, A ∈ D^b_coh(X)` with `E` and `R𝓗om(E, A)` bounded pseudo-coherent, the
following are equivalent: `E` is derived `A`-reflexive; there is an isomorphism
`E ≅ R𝓗om(R𝓗om(E, A), A)`; `Ls^*E` is derived `Ls^*A`-reflexive for every quasi-compact and
quasi-separated étale `s : Y ⟶ X` from a scheme; this holds for some étale presentation.

## Main results

* `isDerivedReflexive_yonedaSpace_iff`: **[AIL11, Proposition 1.3.3]**, (i) ⇔ (ii), for a
  Noetherian scheme.
* `isDerivedReflexive_pull_of_nonempty_iso_bidual`: the pullback of an isomorphism
  `E ≅ R𝓗om(R𝓗om(E, A), A)` makes `Ls^*E` derived `Ls^*A`-reflexive.
* `isDerivedReflexive_of_nonempty_iso_bidual`: **Lemma 8.3**, (2) ⇒ (1).
* `tfae_isDerivedReflexive_nonempty_iso_pull`: **Lemma 8.3**, the four conditions are equivalent.
* `isDerivedReflexive_iff_of_iso`: **Lemma 8.3**, the last claim.
* `isZero_of_iso_biprod`: cancellation for quasi-coherent modules of finite type.
* `isIso_of_isSplitMono_of_iso`: a split monomorphism `i : P ⟶ Q` with `Q ≅ P` is invertible
  when `P` has coherent cohomology.

## Implementation notes

### Rendering

* "A scheme `Y` with an étale morphism to `X`" is an object `U` of the big fppf site with a
  morphism `s : h_U ⟶ X` of algebraic spaces (`yonedaSpace`), `s` étale (AxiomMath's `IsEtale`);
  an étale presentation is such an `s` that is moreover surjective (`IsSurjective`).
* "Noetherian" is `AlgebraicSpace.IsNoetherianSpace`; `D^b_coh(X)` is `AlgebraicSpace.DbCoh`.

### The proposition of Avramov, Iyengar and Lipman

[AIL11, Proposition 1.3.3], (ii) ⇒ (i), is proved by the argument of [AIL10, 2.2 and
Proposition 2.3] (due to Foxby), on a Noetherian scheme `U` regarded as an algebraic space, with
`(-)^† = R𝓗om(-, A)` and `δ` the canonical morphism (`Reflexivity.reflexMap`):

* **Triangle identity** (Stacks 0A89; `reflexMap_comp_map_reflexMap`): `δ_{E^†} ≫ (δ_E)^† = 𝟙`.
  Proved on transposes under `- ⊗^L E ⊣ R𝓗om(E, -)` from the dinaturality of the evaluation
  (`Reflexivity.homEquiv_symm_comp_sheafHom_map`), the naturality of the symmetry and its
  involutivity (`braid_hom_braid_hom`, from the symmetric monoidal structure `Mates.symmetricD`).
* **Naturality** (`comp_reflexMap`): `g ≫ δ_{E'} = δ_E ≫ (g^†)^†`.
* Let `F = E^†`.  By the triangle identity `δ_F` is a split monomorphism, and `F^{††} ≅ F`
  (`(α^†)` for the given `α : E ≅ E^{††}`).  The cohomology sheaves of `F` are coherent (`F` is
  pseudo-coherent with quasi-coherent cohomology, Stacks 0A8A and 08IK), so `δ_F` is an
  isomorphism (`isIso_of_isSplitMono_of_iso`, below).  The triangle identity at `F` makes
  `δ_{F^†} = δ_{E^{††}}` invertible, and naturality along `α` makes `δ_E` invertible.
* **A split monomorphism `i : P ⟶ Q` with `Q ≅ P` is invertible when `P` has coherent
  cohomology** (`isIso_of_isSplitMono_of_iso`): `Q ≅ P ⊕ C` for the cone `C` of `i`, so
  `H^n(P) ≅ H^n(P) ⊕ H^n(C)`, and **cancellation** (`isZero_of_iso_biprod`) gives `H^n(C) = 0`:
  over an affine étale chart `W` the sections `M(W)` of a quasi-coherent module of finite type
  form a finite `Γ(W, 𝒪)`-module (AxiomMath's `module_finite_sections_of_isFiniteTypeOnSite`), a
  surjective endomorphism of a finite module over a commutative ring is injective (Vasconcelos;
  Mathlib's `OrzechProperty.injective_of_surjective_endomorphism`), so `N(W) = 0`, and a module
  vanishing on the affine charts is zero (`isZero_of_forall_isAffineChart_subsingleton`).

The finiteness used is that of `H^n(R𝓗om(E, A))` on `U`.

### Non-vacuity

`FourierMukai.Examples.tfae_isDerivedReflexive_nonempty_iso_pull_nonVacuity`.

## References

* GL26 Lemma 8.3
* [AIL10] L. Avramov, S. B. Iyengar, J. Lipman, *Reflexivity and rigidity for complexes, I:
  Commutative rings*, 2.2 and Proposition 2.3
* [AIL11] L. Avramov, S. B. Iyengar, J. Lipman, *Reflexivity and rigidity for complexes, II:
  Schemes*, Proposition 1.3.3
* Stacks Project, Tags 04LX, 04ZK, 08IK, 08JB, 0A89, 0A8A, 0D0S

## Tags

derived reflexivity, biduality, split monomorphism, coherent cohomology, algebraic spaces
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite
  ZeroObject

namespace FourierMukai.Reflexivity

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

/-! ### Cancellation for coherent modules -/

/-- **A module whose sections over every affine étale chart vanish is zero** (the affine charts
cover; AxiomMath's `exactAt_of_forall_isAffineChart`, as in its
`isZero_of_forall_isAffineChart`). -/
theorem isZero_of_forall_isAffineChart_subsingleton (N : Space.Modules.{u, u} B S hS X.1 X.2)
    (h : ∀ W : SmallEtale B S hS X.1, IsAffineChart B S hS X.1 W →
      Subsingleton (N.val.obj (op W))) : IsZero N := by
  let K :=
    (HomologicalComplex.single (Space.Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ) 0).obj N
  have hK : K.ExactAt 0 := by
    refine exactAt_of_forall_isAffineChart B S hS X.1 X.2 K 0 fun A hA ↦ ?_
    let F := Stacks.Cohomology.SiteInverseLimits.sectionsFunctor
      (smallEtaleRingedSite B S hS X.1 X.2) A
    have : Subsingleton (N.val.obj (op A)) := h A hA
    have hz0 : IsZero (N.val.obj (op A)) := ModuleCat.isZero_of_subsingleton _
    have hz : IsZero (F.obj N) := Functor.map_isZero (forget₂ _ AddCommGrpCat) hz0
    refine HomologicalComplex.ExactAt.of_iso ?_
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app N).symm
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact hz.of_iso (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (F.obj N))
  rw [HomologicalComplex.exactAt_iff_isZero_homology] at hK
  exact hK.of_iso (HomologicalComplex.singleObjHomologySelfIso _ 0 N).symm

/-- **Cancellation for quasi-coherent modules of finite type**: if `M ≅ M ⊕ N` with `M`
quasi-coherent of finite type, then `N = 0`.  Over an affine étale chart `W` the sections of `M`
form a finite module over `Γ(W, 𝒪)` (AxiomMath's `module_finite_sections_of_isFiniteTypeOnSite`),
and the composite `M(W) ≅ M(W) ⊕ N(W) ⟶ M(W)` is a surjective endomorphism, hence injective
(Vasconcelos; Mathlib's `OrzechProperty.injective_of_surjective_endomorphism` for commutative
rings), so `N(W) = 0`; the affine charts cover. -/
theorem isZero_of_iso_biprod {M N : Space.Modules.{u, u} B S hS X.1 X.2}
    (hM : M.IsQuasicoherentOnSite) (hft : SheafOfModules.IsFiniteTypeOnSite M) (e : M ≅ M ⊞ N) :
    IsZero N := by
  refine isZero_of_forall_isAffineChart_subsingleton N fun W hW ↦ ?_
  have := module_finite_sections_of_isFiniteTypeOnSite M hM hft W hW
  have happ : ∀ {P Q R : Space.Modules.{u, u} B S hS X.1 X.2} (a : P ⟶ Q) (b : Q ⟶ R) y,
      (a ≫ b).val.app (op W) y = b.val.app (op W) (a.val.app (op W) y) := fun _ _ _ ↦ rfl
  have hzero : ∀ {P Q : Space.Modules.{u, u} B S hS X.1 X.2} y,
      (0 : P ⟶ Q).val.app (op W) y = 0 := fun _ ↦ rfl
  let f := ((e.hom ≫ biprod.fst).val.app (op W)).hom
  have hsurj : Function.Surjective f := fun y ↦ ⟨(biprod.inl ≫ e.inv).val.app (op W) y, by
    change (((biprod.inl ≫ e.inv) ≫ e.hom ≫ biprod.fst).val.app (op W)) y = y
    simp⟩
  have hinj := OrzechProperty.injective_of_surjective_endomorphism f hsurj
  refine ⟨fun n n' ↦ ?_⟩
  have h0 : ∀ m : N.val.obj (op W), m = 0 := fun m ↦ by
    have hx : (biprod.inr ≫ e.inv).val.app (op W) m = 0 := hinj (by
      change (((biprod.inr ≫ e.inv) ≫ e.hom ≫ biprod.fst).val.app (op W)) m = f 0
      simp [f, hzero])
    have : m = ((biprod.inr ≫ e.inv) ≫ e.hom ≫ biprod.snd).val.app (op W) m := by simp
    rw [this, happ, hx]
    exact map_zero _
  rw [h0 n, h0 n']

/-! ### A split monomorphism onto an isomorphic object -/

/-- **A split monomorphism `i : P ⟶ Q` of `D(X)` with `Q ≅ P` is an isomorphism when the cohomology
sheaves of `P` are quasi-coherent of finite type.**  Complete `i` to a distinguished triangle
`P ⟶ Q ⟶ C ⟶ P[1]`; its third morphism vanishes (`i` is a split monomorphism), so `Q ≅ P ⊕ C`, and
`H^n(P) ≅ H^n(Q) ≅ H^n(P) ⊕ H^n(C)` gives `H^n(C) = 0` (`isZero_of_iso_biprod`); so `C = 0` and `i`
is invertible. -/
theorem isIso_of_isSplitMono_of_iso {P Q : D B S hS X} (i : P ⟶ Q) [IsSplitMono i] (e : Q ≅ P)
    (hP : ∀ n : ℤ,
      ((DerivedCategory.homologyFunctor _ n).obj P).IsQuasicoherentOnSite ∧
        SheafOfModules.IsFiniteTypeOnSite ((DerivedCategory.homologyFunctor _ n).obj P)) :
    IsIso i := by
  obtain ⟨C, p, w, hT⟩ := Pretriangulated.distinguished_cocone_triangle i
  have hw : w = 0 :=
    Pretriangulated.Triangle.mor₃_eq_zero_of_mono₁ _ hT (IsSplitMono.mono i)
  obtain ⟨f, -, -⟩ := Pretriangulated.exists_iso_binaryBiproduct_of_distTriang _ hT hw
  have hC : IsZero C := by
    refine (@DerivedCategory.isZero_iff_forall_isZero_homology
      (Space.Modules.{u, u} B S hS X.1 X.2) _ (SheafOfModules.instAbelian _)
      (HasDerivedCategory.standard _) C).2 fun n ↦ ?_
    let H : D B S hS X ⥤ _ := DerivedCategory.homologyFunctor _ n
    have : H.Additive := inferInstanceAs (DerivedCategory.homologyFunctor _ n).Additive
    have : PreservesFiniteBiproducts H := Functor.preservesFiniteBiproductsOfAdditive H
    have : PreservesBinaryBiproduct P C H := preservesBinaryBiproduct_of_preservesBiproduct H P C
    exact isZero_of_iso_biprod (hP n).1 (hP n).2
      (H.mapIso e.symm ≪≫ H.mapIso f ≪≫ H.mapBiprod P C)
  exact (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hT).1 hC

/-! ### The proposition of Avramov, Iyengar and Lipman -/

/-- `R𝓗om(E, A)` is bounded pseudo-coherent on a Noetherian algebraic space for
`E, A ∈ D^b_coh(X)`, as soon as it is bounded above (Stacks 0D0S and 08IK,
`isPseudoCoherent_smallEtaleDerivedSheafHom`); it is always bounded below (AxiomMath's
`RingedSite.isGE_derivedSheafHomSmall`). -/
theorem isBoundedPseudoCoherent_sheafHomObj_of_isBoundedAbove
    (hX : AlgebraicSpace.IsNoetherianSpace X) {E A : D B S hS X} (hE : DbCoh X E)
    (hA : DbCoh X A)
    (hb : DerivedCategoryB.IsBoundedAbove (sheafHomObj E A)) :
    IsBoundedPseudoCoherent (sheafHomObj E A) := by
  obtain ⟨d, hd⟩ := hE.dbqc.1.2
  obtain ⟨b, hb'⟩ := hA.1.1.1
  have hEd : E.IsLE d := (DerivedCategory.isLE_iff E d).2 hd
  have hAb : A.IsGE b := (DerivedCategory.isGE_iff A b).2 hb'
  have hAc := ((AlgebraicGeometry.Space.isPseudoCoherent_iff_of_isNoetherian B S hS X.1 X.2
    B.contains_terminal hX
    A fun n ↦ hA.1.2 n).1 hA.2).2
  have := smallEtaleRingedSite_essentiallySmall B S hS X.1 X.2
  have hge : DerivedCategory.IsGE (sheafHomObj E A) (b - d) :=
    @DerivedCategory.TStructure.t.isGE_of_iso _ _ _ _ _ _ _ _ _
      (smallEtaleDerivedSheafHomIsoSmall B S hS X E A).symm (b - d)
      (@RingedSite.isGE_derivedSheafHomSmall (smallEtaleRingedSite B S hS X.1 X.2) _ _ _ _ _ _
        E A d b hEd hAb)
  exact isBoundedPseudoCoherent_iff.2
    ⟨⟨⟨b - d, fun n hn ↦ DerivedCategory.isZero_of_isGE _ (b - d) n hn⟩, hb⟩,
    isPseudoCoherent_smallEtaleDerivedSheafHom X hX E A hE.isPseudoCoherent b hAb hAc hb⟩

/-- If the biduality morphism `δ_F` is invertible, so is `δ_{F^†}`, `F^† = R𝓗om(F, A)`: the triangle
identity at `F`. -/
theorem isIso_reflexMap_sheafHomObj (F A : D B S hS X) [IsIso (reflexMap F A)] :
    IsIso (reflexMap (sheafHomObj F A) A) := by
  have h := reflexMap_comp_map_reflexMap F A
  have : IsIso (((AlgebraicSpace.sheafHom _).map (reflexMap F A).op).app A) := inferInstance
  have : IsIso (reflexMap (sheafHomObj F A) A ≫
      ((AlgebraicSpace.sheafHom _).map (reflexMap F A).op).app A) := by
    rw [h]; infer_instance
  exact IsIso.of_isIso_comp_right _ (((AlgebraicSpace.sheafHom _).map (reflexMap F A).op).app A)

/-- Along an isomorphism `α : E ≅ F`, the biduality morphism of `E` is invertible when that of `F`
is, by naturality. -/
theorem isIso_reflexMap_of_iso {E F : D B S hS X} (α : E ≅ F) (A : D B S hS X)
    [IsIso (reflexMap F A)] : IsIso (reflexMap E A) := by
  have hn := comp_reflexMap α.hom A
  have : IsIso (reflexMap E A ≫
      ((AlgebraicSpace.sheafHom _).map (((AlgebraicSpace.sheafHom _).map α.hom.op).app A).op).app
        A) := by
    rw [← hn]; infer_instance
  exact IsIso.of_isIso_comp_right _
    (((AlgebraicSpace.sheafHom _).map (((AlgebraicSpace.sheafHom _).map α.hom.op).app A).op).app A)

/-- **[AIL11, Proposition 1.3.3], (i) ⇔ (ii)**: for a Noetherian scheme `U` and
`F, A ∈ D^b_coh(U)`, `F` is derived `A`-reflexive if and only if `R𝓗om(F, A)` is bounded above and
there is an isomorphism `F ≅ R𝓗om(R𝓗om(F, A), A)`.  The argument is [AIL10, 2.2 and
Proposition 2.3]; see the module docstring.  The scheme is regarded as an algebraic space.

Source statement: "Let $X$ be a noetherian scheme, and $A, F \in D^b_c(X)$.  Then the following
conditions are equivalent.  (i) $F$ is derived $A$-reflexive.  (ii) $\mathbf{R}\mathcal{H}om_X(F, A)
\in D^-(X)$ and there exists an isomorphism in $D(X)$, $F \to
\mathbf{R}\mathcal{H}om_X(\mathbf{R}\mathcal{H}om_X(F, A), A)$." -/
@[paper AIL11 "1.3.3" "(i) and (ii)"]
theorem isDerivedReflexive_yonedaSpace_iff
    {U : BigFppfOver B S hS}
    (hU : AlgebraicSpace.IsNoetherianSpace (AlgebraicGeometry.yonedaSpace B S hS U))
    {E A : D B S hS (AlgebraicGeometry.yonedaSpace B S hS U)} (hE : DbCoh _ E) (hA : DbCoh _ A) :
    IsDerivedReflexive E A ↔ DerivedCategoryB.IsBoundedAbove (sheafHomObj E A) ∧
      Nonempty (E ≅ sheafHomObj (sheafHomObj E A) A) := by
  refine ⟨fun h ↦ ⟨h.boundedPseudoCoherent_sheafHom.isBounded.2, h.nonempty_iso⟩, fun ⟨hb, hα⟩ ↦ ?_⟩
  have hEb : IsBoundedPseudoCoherent E := isBoundedPseudoCoherent_iff.2
    ⟨hE.dbqc.1, hE.isPseudoCoherent⟩
  have hDb := isBoundedPseudoCoherent_sheafHomObj_of_isBoundedAbove hU hE hA hb
  obtain ⟨α⟩ := hα
  -- `F = R𝓗om(E, A)` has quasi-coherent cohomology sheaves of finite type
  have hFqc : AlgebraicSpace.Dqc _ (sheafHomObj E A) :=
    sheafHomObj_mem_Dqc_of_isPseudoCoherent hEb.isPseudoCoherent ⟨hA.dbqc.1.1, hA.dqc⟩
  have hcoh :=
    ((AlgebraicGeometry.Space.isPseudoCoherent_iff_of_isNoetherian B S hS _
      (AlgebraicGeometry.yonedaSpace B S hS U).2 B.contains_terminal hU (sheafHomObj E A) hFqc).1
        hDb.isPseudoCoherent).2
  have hP : ∀ n : ℤ,
      ((DerivedCategory.homologyFunctor _ n).obj (sheafHomObj E A)).IsQuasicoherentOnSite ∧
        SheafOfModules.IsFiniteTypeOnSite
          ((DerivedCategory.homologyFunctor _ n).obj (sheafHomObj E A)) := fun n ↦
    ⟨hFqc n, @isFiniteTypeOnSite_of_isCoherentOnSite B S hS _ _ (hcoh n)⟩
  -- `δ_F` is a split monomorphism (triangle identity at `E`) onto `F^{††} ≅ F`
  have : IsSplitMono (reflexMap (sheafHomObj E A) A) :=
    IsSplitMono.mk' ⟨_, reflexMap_comp_map_reflexMap E A⟩
  have hδF : IsIso (reflexMap (sheafHomObj E A) A) :=
    isIso_of_isSplitMono_of_iso _ (((AlgebraicSpace.sheafHom _).mapIso α.op).app A) hP
  -- `δ_{F^†}` is invertible (triangle identity at `F`), hence `δ_E` (naturality along `α`)
  have := isIso_reflexMap_sheafHomObj (sheafHomObj E A) A
  exact ⟨isIso_reflexMap_of_iso α A, hEb, hDb⟩

/-! ### Lemma 8.3 -/

/-- A quasi-compact and quasi-separated étale morphism to a Noetherian algebraic space has
Noetherian source: étale morphisms are locally of finite type (Stacks 04ZK). -/
theorem isNoetherianSpace_of_isEtale {Y : AlgebraicSpaces B S hS}
    (hX : AlgebraicSpace.IsNoetherianSpace X) (s : Y ⟶ X) (hs : IsEtale B S hS s.hom)
    (hqc : IsQuasiCompact B S hS s.hom) (hqs : IsQuasiSeparated B S hS s.hom) :
    AlgebraicSpace.IsNoetherianSpace Y :=
  ⟨isQuasiCompactSpace_of_isQuasiCompact B S hS X.2 hX.1 s.hom hqc,
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS B.contains_terminal Y.2 hX.2.1 hqs,
    isLocallyNoetherian_of_isLocallyOfFiniteType B S hS Y.2 X.2 s.hom
      (isLocallyOfFiniteType_of_isEtale' B S hS s.hom hs) hX.2.2⟩

/-- **Lemma 8.3**, the common step of (2) ⇒ (1) and (2) ⇒ (3): for `X` Noetherian and
`s : U ⟶ X` étale, quasi-compact and quasi-separated from a scheme, an isomorphism
`E ≅ R𝓗om(R𝓗om(E, A), A)` makes `Ls^*E` derived `Ls^*A`-reflexive.  The isomorphism is pulled back
along `s` (Stacks 04LX and 08JB), and [AIL11, Proposition 1.3.3] applies on `U`. -/
theorem isDerivedReflexive_pull_of_nonempty_iso_bidual
    (hX : AlgebraicSpace.IsNoetherianSpace X) {E A : D B S hS X} (hE : DbCoh X E)
    (hA : DbCoh X A)
    (hDb : IsBoundedPseudoCoherent (sheafHomObj E A))
    (hα : Nonempty (E ≅ sheafHomObj (sheafHomObj E A) A)) {U : BigFppfOver B S hS}
    (s : AlgebraicGeometry.yonedaSpace B S hS U ⟶ X) (hs : IsEtale B S hS s.hom)
    (hqc : IsQuasiCompact B S hS s.hom) (hqs : IsQuasiSeparated B S hS s.hom) :
    IsDerivedReflexive ((pull s).obj E) ((pull s).obj A) := by
  obtain ⟨α⟩ := hα
  have hfl : AlgebraicSpace.IsFlatHom s := isFlat_of_isEtale B S hS hs
  have hpull {F : D B S hS X} (hF : DbCoh X F) : DbCoh _ ((pull s).obj F) :=
    dbCoh_iff.2 ⟨⟨isBounded_pull_of_isFlat s hfl hF.dbqc.1,
      derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS s F hF.dqc⟩,
      AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback s F
        hF.isPseudoCoherent⟩
  have (F G : D B S hS X) : IsIso (sheafHomPullbackMap s F G) :=
    Space.isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale s hs _ _
  refine (isDerivedReflexive_yonedaSpace_iff (isNoetherianSpace_of_isEtale hX s hs hqc hqs)
    (hpull hE) (hpull hA)).2
      ⟨((hDb.pull s hfl).of_iso (asIso (sheafHomPullbackMap s E A))).isBounded.2,
        ⟨?_⟩⟩
  exact (pull s).mapIso α ≪≫ asIso (sheafHomPullbackMap s (sheafHomObj E A) A) ≪≫
    (((AlgebraicSpace.sheafHom _).mapIso (asIso (sheafHomPullbackMap s E A)).op).app
      ((pull s).obj A)).symm

/-- On a Noetherian algebraic space `X`, an étale morphism from an affine scheme is quasi-compact
and quasi-separated; with Stacks 03H6 there is an étale presentation of this kind. -/
theorem exists_qcqs_etale_chart
    (hX : AlgebraicSpace.IsNoetherianSpace X) :
    ∃ (U : BigFppfOver B S hS) (s : AlgebraicGeometry.yonedaSpace B S hS U ⟶ X),
      IsEtale B S hS s.hom ∧ IsSurjective B S hS s.hom ∧ IsQuasiCompact B S hS s.hom ∧
        IsQuasiSeparated B S hS s.hom := by
  obtain ⟨U, s, hU, hs, hsurj⟩ := RelativelyPerfect.exists_affine_etale_chart X hX.1
  exact ⟨U, s, hs, hsurj,
    isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal X.2 hX.2.1
      (isQuasiCompactSpace_yoneda_of_isAffine B S hS U hU) s.hom,
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS B.contains_terminal
      (isAlgebraicSpace_yoneda B S hS U)
      (isAbsolutelyQuasiSeparated_yoneda_of_isAffine B S hS B.contains_terminal U hU) s.hom⟩

variable (B S hS) in
/-- **Lemma 8.3, (2) ⇒ (1)** (`lem:derived_reflexive_by_covers`): for `X` Noetherian,
`A ∈ D^b_coh(X)` and `E`, `R𝓗om(E, A)` bounded pseudo-coherent, an isomorphism
`E ≅ R𝓗om(R𝓗om(E, A), A)` makes `E` derived `A`-reflexive.  Over an étale presentation
`s : U ⟶ X` the canonical morphism of `Ls^*E` is an isomorphism
(`isDerivedReflexive_pull_of_nonempty_iso_bidual`), so the canonical morphism of `E` is one by
Lemma 2.14. -/
theorem isDerivedReflexive_of_nonempty_iso_bidual
    (X : AlgebraicSpaces B S hS) (hX : AlgebraicSpace.IsNoetherianSpace X) (E A : D B S hS X)
    (hA : DbCoh X A) (hEb : IsBoundedPseudoCoherent E)
    (hDb : IsBoundedPseudoCoherent (sheafHomObj E A))
    (hα : Nonempty (E ≅ sheafHomObj (sheafHomObj E A) A)) : IsDerivedReflexive E A := by
  have hEqc : AlgebraicSpace.Dqc X E := by
    have : (AlgebraicSpace.Dqc X).IsClosedUnderIsomorphisms :=
      AlgebraicSpace.isClosedUnderIsomorphisms_dqc X
    obtain ⟨α⟩ := hα
    exact (AlgebraicSpace.Dqc X).prop_of_iso α.symm
      (sheafHomObj_mem_Dqc_of_isPseudoCoherent hDb.isPseudoCoherent
        ⟨hA.dbqc.1.1, hA.dqc⟩)
  obtain ⟨U, s, hs, hsurj, hqc, hqs⟩ := exists_qcqs_etale_chart hX
  exact isDerivedReflexive_of_pull s hs hsurj hEqc ⟨hA.dbqc.1.1, hA.dqc⟩ hEb hDb
    (isDerivedReflexive_pull_of_nonempty_iso_bidual hX
      ⟨⟨hEb.isBounded, fun n ↦ hEqc n⟩, hEb.isPseudoCoherent⟩ hA hDb hα s hs hqc hqs)

/-- **Lemma 8.3** (`lem:derived_reflexive_by_covers`), all four conditions: for `X` Noetherian and
`E, A ∈ D^b_coh(X)` with `E`, `R𝓗om(E, A)` bounded pseudo-coherent, the following are equivalent:
(1) `E` is derived `A`-reflexive; (2) there is an isomorphism `E ≅ R𝓗om(R𝓗om(E, A), A)`;
(3) `Ls^*E` is derived `Ls^*A`-reflexive for every quasi-compact and quasi-separated étale
`s : Y ⟶ X` from a scheme; (4) this holds for some étale presentation `s`.

Source statement: Let $X$ be a Noetherian algebraic space. Consider $E,A\in
D^b_{\operatorname{coh}}(X)$ such that $E$ and $\mathbb{R}\mathcal{H}\mathit{om}(E, A)$ are bounded
pseudocoherent complexes. Then the following are equivalent: (1) $E$ is derived $A$-reflexive (2)
there exists an isomorphism $E\to
\mathbb{R}\mathcal{H}\mathit{om}(\mathbb{R}\mathcal{H}\mathit{om}(E, A), A)$ (3) $\mathbf{L}s^\ast
E$ is derived $\mathbf{L}s^\ast A$-reflexive for every quasi-compact quasi-separated étale morphism
$s\colon Y \to X$ from a scheme (4) there exists an étale presentation $s\colon Y \to X$ such that
$\mathbf{L}s^\ast E$ is derived $\mathbf{L}s^\ast A$-reflexive. [...] -/
@[paper GL26 "lem:derived_reflexive_by_covers" "(equivalences)"]
theorem tfae_isDerivedReflexive_nonempty_iso_pull
    {X : AlgebraicSpaces B S hS} (hX : AlgebraicSpace.IsNoetherianSpace X) {E A : D B S hS X}
    (hE : DbCoh X E) (hA : DbCoh X A) (hEb : IsBoundedPseudoCoherent E)
    (hDb : IsBoundedPseudoCoherent (sheafHomObj E A)) :
    List.TFAE
      [IsDerivedReflexive E A,
        Nonempty (E ≅ sheafHomObj (sheafHomObj E A) A),
        ∀ (U : BigFppfOver B S hS) (s : AlgebraicGeometry.yonedaSpace B S hS U ⟶ X),
          IsEtale B S hS s.hom → IsQuasiCompact B S hS s.hom → IsQuasiSeparated B S hS s.hom →
            IsDerivedReflexive ((pull s).obj E) ((pull s).obj A),
        ∃ (U : BigFppfOver B S hS) (s : AlgebraicGeometry.yonedaSpace B S hS U ⟶ X),
          IsEtale B S hS s.hom ∧ IsSurjective B S hS s.hom ∧
            IsDerivedReflexive ((pull s).obj E) ((pull s).obj A)] := by
  tfae_have 1 → 2 := IsDerivedReflexive.nonempty_iso
  tfae_have 2 → 1 := isDerivedReflexive_of_nonempty_iso_bidual B S hS X hX E A hA hEb hDb
  tfae_have 2 → 3 := fun h _ s hs hqc hqs ↦
    isDerivedReflexive_pull_of_nonempty_iso_bidual hX hE hA hDb h s hs hqc hqs
  tfae_have 3 → 4 := fun h ↦ by
    obtain ⟨U, s, hs, hsurj, hqc, hqs⟩ := exists_qcqs_etale_chart hX
    exact ⟨U, s, hs, hsurj, h U s hs hqc hqs⟩
  tfae_have 4 → 1 := fun ⟨U, s, hs, hsurj, h⟩ ↦
    isDerivedReflexive_of_pull s hs hsurj
      hE.dqc ⟨hA.dbqc.1.1, hA.dqc⟩ hEb hDb h
  tfae_finish

/-- **Lemma 8.3, last claim** (`lem:derived_reflexive_by_covers`): for `X` Noetherian,
`A ∈ D^b_coh(X)` and `A ≅ A'` in `D(X)`, `E` is derived `A`-reflexive iff it is derived
`A'`-reflexive.  The canonical isomorphism for `A` followed by the isomorphism of double duals
induced by `A ≅ A'` is an isomorphism `E ≅ R𝓗om(R𝓗om(E, A'), A')`, and (2) ⇒ (1) applies.

Source statement: "Let $X$ be a Noetherian algebraic space. Consider $E,A\in
D^b_{\operatorname{coh}}(X)$ such that $E$ and $\operatorname{\mathbb{R}\mathcal{H}\!
\mathit{om}}(E, A)$ are bounded pseudocoherent complexes. [...] Moreover, if $A$ and $B$ are
isomorphic objects of $D(X)$, then $E$ is derived $A$-reflexive if, and only if, it is derived
$B$-reflexive." -/
@[paper GL26 "lem:derived_reflexive_by_covers" "(last claim)"]
theorem isDerivedReflexive_iff_of_iso
    (hX : AlgebraicSpace.IsNoetherianSpace X) {E A A' : D B S hS X} (hA : DbCoh X A)
    (α : A ≅ A') :
    IsDerivedReflexive E A ↔ IsDerivedReflexive E A' := by
  have key {A A' : D B S hS X} (hA' : DbCoh X A') (α : A ≅ A') (h : IsDerivedReflexive E A) :
      IsDerivedReflexive E A' := by
    obtain ⟨ε⟩ := h.nonempty_iso
    exact isDerivedReflexive_of_nonempty_iso_bidual B S hS X hX E A' hA' h.boundedPseudoCoherent
      (h.boundedPseudoCoherent_sheafHom.of_iso (((AlgebraicSpace.sheafHom X).obj (op E)).mapIso α))
      ⟨ε ≪≫ doubleDualIsoOfIso E α⟩
  have hA' : DbCoh X A' := dbCoh_iff.2
    ⟨Perfectness.dbqc_of_iso α hA.dbqc, isPseudoCoherent_of_iso α hA.isPseudoCoherent⟩
  exact ⟨key hA' α, key hA α.symm⟩

end FourierMukai.Reflexivity
