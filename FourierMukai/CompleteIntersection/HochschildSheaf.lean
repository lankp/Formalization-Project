/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CompleteIntersection.ClosedSubschemeSheafExt
public import FourierMukai.ForStacks.AlgebraicGeometry.DerivedPushforwardAffine
public import FourierMukai.Tags.Attribute
public import StacksFrontier.AlgebraicGeometry.CoherentPullback.Basic

/-!
# The second Hochschild cohomology sheaf of a separated scheme

For a separated morphism $f \colon X \to S$ locally of finite type to a locally Noetherian scheme,
with diagonal $\Delta \colon X \to X \times_S X$, the sheaf $\mathcal{E}xt^2(R\Delta_*\mathcal{O}_X,
R\Delta_*\mathcal{O}_X)$ is the direct image of a coherent $\mathcal{O}_X$-module $\mathcal{V}$.
This is the first claim of [Lan26l, Lemma 5.2] (`lem:global_hoch`), where $S$ is the spectrum of a
field and $f$ is proper.

## Main definitions

* `FourierMukai.CompleteIntersection.derivedPushforwardHochschildSheafIso`: the isomorphism
  $R\Delta_*\mathcal{V} \cong \mathcal{E}xt^2(R\Delta_*\mathcal{O}_X, R\Delta_*\mathcal{O}_X)$.

## Main results

* `isIso_unit_app_derivedSheafExt_derivedPushforwardStructureSheaf` (namespace
  `FourierMukai.CompleteIntersection`): for a closed immersion $i \colon Z \to Y$ into a locally
  Noetherian scheme, $\mathcal{E}xt^q(Ri_*\mathcal{O}_Z, Ri_*\mathcal{O}_Z)$ is the direct image of
  its pullback.
* `FourierMukai.CompleteIntersection.isCoherent_hochschildSheaf`: $\mathcal{V}$ is coherent.

## Implementation notes

The derived categories are the standard model.  The module $\mathcal{V}$ is
`FourierMukai.CompleteIntersection.hochschildSheaf`.

## References

* [Lan26l], Lemma 5.2 (`lem:global_hoch`)
* [Stacks, Tags 01QY, 08KS, 0D0C, 0G9R]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace FourierMukai.CompleteIntersection

section ClosedImmersion

variable {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsLocallyNoetherian Y] [IsClosedImmersion i] (q : ℤ)

/-- The sheaf `hochschildSheaf f` is the pullback along the diagonal of the second `Ext` sheaf of
its structure sheaf. -/
theorem hochschildSheaf_eq {X S : Scheme.{u}} (f : X ⟶ S) :
    hochschildSheaf f = (Scheme.Modules.pullback (Limits.pullback.diagonal f)).obj
      (Stacks.SheafOfModules.derivedSheafExt (Limits.pullback f f).sheaf
        (derivedPushforwardStructureSheaf (Limits.pullback.diagonal f))
        (derivedPushforwardStructureSheaf (Limits.pullback.diagonal f)) 2) :=
  rfl

/-- For a closed immersion $i \colon Z \to Y$ into a locally Noetherian scheme and every $q$, the
sheaf $\mathcal{E}xt^q(Ri_*\mathcal{O}_Z, Ri_*\mathcal{O}_Z)$ is coherent
([Stacks, Tag 0D0C]). -/
theorem isCoherent_derivedSheafExt_derivedPushforwardStructureSheaf :
    (Stacks.SheafOfModules.derivedSheafExt Y.sheaf (derivedPushforwardStructureSheaf i)
      (derivedPushforwardStructureSheaf i) q).IsCoherent :=
  isCoherent_derivedSheafExt _ _
    (derivedCategoryBBounded_isCoherent_derivedPushforwardStructureSheaf i)
    (derivedCategoryBBounded_isCoherent_derivedPushforwardStructureSheaf i) q

/-- For a closed immersion $i \colon Z \to Y$ into a locally Noetherian scheme and every $q$, the
adjunction morphism $\mathcal{E} \to i_*i^*\mathcal{E}$ is an isomorphism for $\mathcal{E} :=
\mathcal{E}xt^q(Ri_*\mathcal{O}_Z, Ri_*\mathcal{O}_Z)$, as $\mathcal{E}$ is annihilated by the ideal
sheaf of $Z$ (`Stacks.ClosedImmersion.isIso_unit_app_of_smul_eq_zero`, [Stacks, Tag 08KS]). -/
theorem isIso_unit_app_derivedSheafExt_derivedPushforwardStructureSheaf :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
      (Stacks.SheafOfModules.derivedSheafExt Y.sheaf (derivedPushforwardStructureSheaf i)
        (derivedPushforwardStructureSheaf i) q)) :=
  Stacks.ClosedImmersion.isIso_unit_app_of_smul_eq_zero i _
    (annihilatedByKer_derivedSheafExt_derivedPushforwardStructureSheaf i q)

end ClosedImmersion

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsLocallyNoetherian S] [LocallyOfFiniteType f]

variable [IsSeparated f]

/-- **Lemma 5.2** (`lem:global_hoch`), first claim, the coherence of $\mathcal{V}$.  Let $f \colon X
\to S$ be separated and locally of finite type with $S$ locally Noetherian, for example a proper
scheme over a field.  Then the $\mathcal{O}_X$-module $\mathcal{V} = \Delta^*\mathcal{E}xt^2(
R\Delta_*\mathcal{O}_X, R\Delta_*\mathcal{O}_X)$ is coherent.

Source statement: Let $X$ be a proper $k$-scheme. Denote by $\Delta\colon X\to X\times_k X$ the
diagonal. There exists a coherent $\mathcal{O}_X$-module $\mathcal{V}$ together with a
canonical isomorphism $\mathbf{R}\Delta_\ast \mathcal{V} \cong
\operatorname{\mathcal{E}\!\mathit{xt}}^2 (\mathbf{R}\Delta_\ast \mathcal{O}_X,
\mathbf{R}\Delta_\ast \mathcal{O}_X)$.

The isomorphism is `derivedPushforwardHochschildSheafIso`. -/
@[paper Lan26l "lem:global_hoch" "(first claim, coherence)"]
theorem isCoherent_hochschildSheaf : (hochschildSheaf f).IsCoherent := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f f ≫ f)
  have := isCoherent_derivedSheafExt_derivedPushforwardStructureSheaf (pullback.diagonal f) 2
  rw [hochschildSheaf_eq]
  exact isCoherent_pullback _ _

/-- Let $f \colon X \to S$ be separated and locally of finite type with $S$ locally Noetherian, and
$\Delta \colon X \to X \times_S X$ its diagonal.  This is the isomorphism $\mathcal{E}xt^2(
R\Delta_*\mathcal{O}_X, R\Delta_*\mathcal{O}_X) \cong \Delta_*\mathcal{V}$ given by the adjunction
morphism of $\Delta^* \dashv \Delta_*$. -/
def derivedSheafExtIsoPushforwardHochschildSheaf :
    Stacks.SheafOfModules.derivedSheafExt (pullback f f).sheaf
        (derivedPushforwardStructureSheaf (pullback.diagonal f))
        (derivedPushforwardStructureSheaf (pullback.diagonal f)) 2 ≅
      (Scheme.Modules.pushforward (pullback.diagonal f)).obj (hochschildSheaf f) :=
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f f ≫ f)
  @asIso _ _ _ _ ((Scheme.Modules.pullbackPushforwardAdjunction (pullback.diagonal f)).unit.app _)
    (isIso_unit_app_derivedSheafExt_derivedPushforwardStructureSheaf (pullback.diagonal f) 2)

/-- The isomorphism `derivedSheafExtIsoPushforwardHochschildSheaf` is the adjunction morphism. -/
@[simp]
theorem derivedSheafExtIsoPushforwardHochschildSheaf_hom :
    (derivedSheafExtIsoPushforwardHochschildSheaf f).hom =
      (Scheme.Modules.pullbackPushforwardAdjunction (pullback.diagonal f)).unit.app _ :=
  rfl

/-- For $\mathcal{V}$ as in `hochschildSheaf`, the canonical isomorphism $R\Delta_*\mathcal{V} \cong
\Delta_*\mathcal{V}$, as the diagonal $\Delta$ is affine and $\mathcal{V}$ is quasi-coherent
(`AlgebraicGeometry.Scheme.Modules.derivedPushforwardModulesSingleIso`,
[Stacks, Tag 0G9R]). -/
def derivedPushforwardHochschildSheafIsoSingle :
    (derivedPushforwardModules (pullback.diagonal f)).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj (hochschildSheaf f)) ≅
      (DerivedCategory.singleFunctor (pullback f f).Modules 0).obj
        ((Scheme.Modules.pushforward (pullback.diagonal f)).obj (hochschildSheaf f)) :=
  have := isCoherent_hochschildSheaf f
  have : (hochschildSheaf f).IsQuasicoherent := isQuasicoherent_of_isCoherent _
  (Scheme.Modules.derivedPushforwardModulesSingleIso
    (pullback.diagonal f) (hochschildSheaf f)).symm

/-- **Lemma 5.2** (`lem:global_hoch`), first claim, the isomorphism.  Let $f \colon X \to S$ be
separated and locally of finite type with $S$ locally Noetherian, and $\Delta \colon X \to X
\times_S X$ its diagonal.  This is the isomorphism $R\Delta_*\mathcal{V} \cong \mathcal{E}xt^2(
R\Delta_*\mathcal{O}_X, R\Delta_*\mathcal{O}_X)$ in $D(X \times_S X)$ for the coherent module
$\mathcal{V}$ of `hochschildSheaf`: the composite of $R\Delta_*\mathcal{V} \cong
\Delta_*\mathcal{V}$, as $\Delta$ is affine, with the inverse of the adjunction morphism
$\mathcal{E}xt^2(R\Delta_*\mathcal{O}_X, R\Delta_*\mathcal{O}_X) \to \Delta_*\mathcal{V}$
(`derivedSheafExtIsoPushforwardHochschildSheaf`).

Source statement: Let $X$ be a proper $k$-scheme. Denote by $\Delta\colon X\to X\times_k X$ the
diagonal. There exists a coherent $\mathcal{O}_X$-module $\mathcal{V}$ together with a
canonical isomorphism $\mathbf{R}\Delta_\ast \mathcal{V} \cong
\operatorname{\mathcal{E}\!\mathit{xt}}^2 (\mathbf{R}\Delta_\ast \mathcal{O}_X,
\mathbf{R}\Delta_\ast \mathcal{O}_X)$.

The printed statement is the case of a proper scheme $X$ over $S = \operatorname{Spec}(k)$ for a
field $k$.  The coherence of $\mathcal{V}$ is `isCoherent_hochschildSheaf`. -/
@[paper Lan26l "lem:global_hoch" "(first claim, isomorphism)"]
def derivedPushforwardHochschildSheafIso :
    (derivedPushforwardModules (pullback.diagonal f)).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj (hochschildSheaf f)) ≅
      (DerivedCategory.singleFunctor (pullback f f).Modules 0).obj
        (Stacks.SheafOfModules.derivedSheafExt (pullback f f).sheaf
          (derivedPushforwardStructureSheaf (pullback.diagonal f))
          (derivedPushforwardStructureSheaf (pullback.diagonal f)) 2) :=
  derivedPushforwardHochschildSheafIsoSingle f ≪≫
    (DerivedCategory.singleFunctor (pullback f f).Modules 0).mapIso
      (derivedSheafExtIsoPushforwardHochschildSheaf f).symm

/-- The isomorphism of `derivedPushforwardHochschildSheafIso` is given by the adjunction morphism
$\mathcal{E} \to \Delta_*\Delta^*\mathcal{E} = \Delta_*\mathcal{V}$, $\mathcal{E} =
\mathcal{E}xt^2(R\Delta_*\mathcal{O}_X, R\Delta_*\mathcal{O}_X)$: its inverse is this morphism
(`derivedSheafExtIsoPushforwardHochschildSheaf_hom`) followed by $\Delta_*\mathcal{V} \cong
R\Delta_*\mathcal{V}$. -/
theorem derivedPushforwardHochschildSheafIso_inv :
    (derivedPushforwardHochschildSheafIso f).inv =
      (DerivedCategory.singleFunctor (pullback f f).Modules 0).map
          (derivedSheafExtIsoPushforwardHochschildSheaf f).hom ≫
        (derivedPushforwardHochschildSheafIsoSingle f).inv :=
  rfl

end FourierMukai.CompleteIntersection
