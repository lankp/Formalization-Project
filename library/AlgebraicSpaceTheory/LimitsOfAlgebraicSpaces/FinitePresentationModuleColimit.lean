/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/FinitePresentationModuleFullness.lean and
StacksFrontier/AlgebraicGeometry/Spaces/Limits/FinitePresentationModuleBaseChangeFullness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the statements and the proofs.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationModuleAffineSystem
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ModuleSupportProperBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentSituation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.ModulePullbackFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackQuasicoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardIdIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import Preliminaries.Categories.Functor.ConjugateHom
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import SchemeTheory.LimitsOfSchemes.ExtendScalarsCancel
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineChartSystem

/-!
# Morphisms of finitely presented modules on a limit of algebraic spaces

Let `X = lim X_j` be a cofiltered limit of algebraic spaces with affine transition morphisms, and
`R ⟶ X_l` a morphism from a quasi-compact algebraic space.  A morphism between finitely presented
modules on `X ×_{X_l} R` comes from some `X_j ×_{X_l} R`, and two that agree on `X ×_{X_l} R` agree
on some `X_j ×_{X_l} R`.  Points of the fibre products with values in a test space replace the fibre
products.

## Main results

* `AlgebraicGeometry.Space.exists_forall_modulePullback_map_eq`: descent of equalities.
* `AlgebraicGeometry.Space.exists_moduleHomRestrict_eq_of_isPullback`: descent of morphisms.

## References

* [Stacks Project, Tag 07V7](https://stacks.math.columbia.edu/tag/07V7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Étale coverings by one morphism -/

section Covering

variable {U X U' X' : AlgebraicSpaces B S hS} {g : U ⟶ X}

/-- An étale morphism that is surjective on points is an étale covering. -/
theorem isEtaleCovering_unit (hg : IsEtale B S hS g.hom) (hs : IsSurjective B S hS g.hom) :
    IsEtaleCovering B S hS (fun _ : Unit ↦ U.1) (fun _ ↦ g.hom) where
  target_isAlgebraicSpace := X.2
  source_isAlgebraicSpace := fun _ ↦ U.2
  etale := fun _ ↦ hg
  jointly_surjective := Set.eq_univ_iff_forall.2 fun x ↦ Set.mem_iUnion.2 ⟨(), hs x⟩

/-- An étale covering by one morphism is surjective on points. -/
theorem IsEtaleCovering.isSurjective
    (hg : IsEtaleCovering B S hS (fun _ : Unit ↦ U.1) (fun _ ↦ g.hom)) :
    IsSurjective B S hS g.hom := fun x ↦ by
  obtain ⟨_, hx⟩ := Set.mem_iUnion.1 (hg.jointly_surjective ▸ Set.mem_univ x)
  exact hx

/-- A base change of an étale covering by one morphism is one. -/
theorem IsEtaleCovering.of_isPullback
    (hg : IsEtaleCovering B S hS (fun _ : Unit ↦ U.1) (fun _ ↦ g.hom)) {a : U' ⟶ U} {g' : U' ⟶ X'}
    {b : X' ⟶ X} (sq : IsPullback a g' g b) :
    IsEtaleCovering B S hS (fun _ : Unit ↦ U'.1) (fun _ ↦ g'.hom) :=
  isEtaleCovering_unit (isEtale_of_isPullback B S hS a g' g b sq (hg.etale ()))
    (isSurjective_of_isPullback B S hS sq hg.isSurjective)

/-- A quasi-compact algebraic space has an étale covering by an affine scheme of the site. -/
theorem exists_isEtaleCovering_schemeSpace (hX : IsQuasiCompactSpace B S hS X.1) :
    ∃ (V : BigFppfOver B S hS) (v : schemeSpace V ⟶ X),
      IsAffine ((BigFppfOver.toScheme B S hS).obj V) ∧
        IsEtaleCovering B S hS (fun _ : Unit ↦ (schemeSpace V).1) (fun _ ↦ v.hom) := by
  obtain ⟨V, v, hV, hs, he⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1 hX
  exact ⟨V, ObjectProperty.homMk v, hV,
    isEtaleCovering_unit he (isSurjective_of_presheafSurjective B S hS _ hs)⟩

end Covering

/-- The fibre product of quasi-compact algebraic spaces over a quasi-separated one is quasi-compact,
and that of quasi-separated ones is quasi-separated. -/
theorem exists_isPullback {Y₁ Y₂ Z : AlgebraicSpaces B S hS}
    (f : Y₁ ⟶ Z) (g : Y₂ ⟶ Z) :
    ∃ (P : AlgebraicSpaces B S hS) (a : P ⟶ Y₁) (b : P ⟶ Y₂), IsPullback a b f g ∧
      (IsQuasiCompactSpace B S hS Y₁.1 → IsQuasiCompactSpace B S hS Y₂.1 →
        IsAbsolutelyQuasiSeparated B S hS Z.1 → IsQuasiCompactSpace B S hS P.1) ∧
      (IsAbsolutelyQuasiSeparated B S hS Y₁.1 → IsAbsolutelyQuasiSeparated B S hS Y₂.1 →
        IsAbsolutelyQuasiSeparated B S hS P.1) :=
  ⟨_, _, _, AlgebraicSpaces.isPullback_fiberProduct B S hS f g,
    isQuasiCompactSpace_pullback B S hS f.hom g.hom Y₁.2 Z.2,
    isAbsolutelyQuasiSeparated_pullback B S hS f.hom g.hom Y₁.2 Y₂.2 Z.2⟩

/-! ### Affine charts of a system -/

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ AlgebraicSpaces B S hS}
  {c : Cone D}

/-- Let `X = lim D` and `v : V ⟶ D l` a morphism from an affine scheme of the site.  The fibre
products `D j ×_{D l} V` are a system `E` of affine schemes of the site, whose limit in the site and
in schemes is `X ×_{D l} V`. -/
private theorem exists_affine_chart_system
    (hD : ∀ {i j : I} (e : i ⟶ j), IsAffineHom B S hS (D.map e).hom)
    (hc : IsLimit ((ObjectProperty.ι _).mapCone c))
    (hL : SiteContainsBaseChangeLimits B S hS (D ⋙ ObjectProperty.ι _)) {l : I}
    {V : BigFppfOver B S hS} (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V))
    (v : schemeSpace V ⟶ D.obj l) :
    ∃ (E : Over l ⥤ BigFppfOver B S hS) (cE : Cone E)
      (s : ∀ j, schemeSpace (E.obj j) ⟶ D.obj j.left)
      (b : ∀ j, schemeSpace (E.obj j) ⟶ schemeSpace V)
      (t : schemeSpace cE.pt ⟶ c.pt),
      (∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj (E.obj j))) ∧
        Nonempty (IsLimit ((BigFppfOver.toScheme B S hS).mapCone cE)) ∧
        (∀ j, IsPullback (s j) (b j) (D.map j.hom) v) ∧
        (∀ {j k} (e : j ⟶ k), schemeSpaceMap (E.map e) ≫ s k = s j ≫ D.map e.left) ∧
        (∀ {j k} (e : j ⟶ k), schemeSpaceMap (E.map e) ≫ b k = b j) ∧
        ∀ j, IsPullback t (schemeSpaceMap (coneLeg B S hS E cE j)) (c.π.app j.left) (s j) := by
  let C := affineChartSystem B S hS l (D ⋙ ObjectProperty.ι _) ⟨V, hV⟩ v.hom hD
  let L := C.limitBridgeOfLimitInSite (C.limitInSite_of_siteContainsBaseChangeLimits hL)
  let e := hc.conePointUniqueUpToIso (limit.isLimit _)
  have he (j : I) : e.inv ≫ (c.π.app j).hom = limit.π (D ⋙ ObjectProperty.ι _) j :=
    hc.conePointUniqueUpToIso_inv_comp (limit.isLimit _) j
  refine ⟨C.siteDiagram, L.cone, fun j ↦ ObjectProperty.homMk (C.stageMap j),
    fun j ↦ ObjectProperty.homMk (C.baseMap j), ObjectProperty.homMk (L.toLimit ≫ e.inv),
    C.isAffine_obj, ⟨L.schemeIsLimit⟩, fun j ↦ ?_, fun a ↦ ?_, fun a ↦ ?_, fun j ↦ ?_⟩
  · have h := C.isPullback j
    exact .of_map (ObjectProperty.ι _) (ObjectProperty.hom_ext _ h.w) h
  · exact ObjectProperty.hom_ext _ (C.stageMap_naturality a)
  · exact ObjectProperty.hom_ext _ (C.baseMap_naturality a)
  · have h : IsPullback (L.toLimit ≫ e.inv) (yoneda.map (L.cone.π.app j)) (c.π.app j.left).hom
        (C.stageMap j) :=
      (L.isPullback_stage j).of_iso (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _) (by simp)
        (by simp) (by simp [he]) (by simp)
    exact .of_map (ObjectProperty.ι _) (ObjectProperty.hom_ext _ h.w) h

/-- Let `X = lim D`, let `R ⟶ D l` be a morphism from a quasi-compact algebraic space, and let
`P = X ×_{D l} R`.  There is a cofiltered system `E` of affine schemes of the site with a limit in
the site and in schemes, with étale coverings `E j ⟶ D j ×_{D l} R` and `lim E ⟶ P`, all compatible,
and `lim E = X ×_{D j} E j`. -/
theorem exists_affine_covering_system
    (hD : ∀ {i j : I} (e : i ⟶ j), IsAffineHom B S hS (D.map e).hom)
    (hc : IsLimit ((ObjectProperty.ι _).mapCone c))
    (hL : SiteContainsBaseChangeLimits B S hS (D ⋙ ObjectProperty.ι _)) {l : I}
    {R P : AlgebraicSpaces B S hS} (hR : IsQuasiCompactSpace B S hS R.1) {r : R ⟶ D.obj l}
    {t₀ : P ⟶ c.pt} {w₀ : P ⟶ R} (sq : IsPullback t₀ w₀ (c.π.app l) r) :
    ∃ (E : Over l ⥤ BigFppfOver B S hS) (cE : Cone E)
      (s : ∀ j, schemeSpace (E.obj j) ⟶ D.obj j.left) (β : ∀ j, schemeSpace (E.obj j) ⟶ R)
      (u : schemeSpace cE.pt ⟶ P),
      (∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj (E.obj j))) ∧
        Nonempty (IsLimit ((BigFppfOver.toScheme B S hS).mapCone cE)) ∧
        (∀ j, s j ≫ D.map j.hom = β j ≫ r) ∧
        (∀ {j k} (e : j ⟶ k), schemeSpaceMap (E.map e) ≫ s k = s j ≫ D.map e.left) ∧
        (∀ {j k} (e : j ⟶ k), schemeSpaceMap (E.map e) ≫ β k = β j) ∧
        (∀ j {Q : AlgebraicSpaces B S hS} {t : Q ⟶ D.obj j.left} {w : Q ⟶ R},
          IsPullback t w (D.map j.hom) r → ∀ σ : schemeSpace (E.obj j) ⟶ Q, σ ≫ t = s j →
            σ ≫ w = β j → IsEtaleCovering B S hS (fun _ : Unit ↦ (schemeSpace (E.obj j)).1)
              (fun _ ↦ σ.hom)) ∧
        IsEtaleCovering B S hS (fun _ : Unit ↦ (schemeSpace cE.pt).1) (fun _ ↦ u.hom) ∧
        (∀ j, schemeSpaceMap (coneLeg B S hS E cE j) ≫ β j = u ≫ w₀) ∧
        ∀ j, IsPullback (u ≫ t₀) (schemeSpaceMap (coneLeg B S hS E cE j)) (c.π.app j.left)
          (s j) := by
  obtain ⟨V, v, hV, hv⟩ := exists_isEtaleCovering_schemeSpace hR
  obtain ⟨E, cE, s, b, t, hE, hcE, hs, hsE, hb, ht⟩ :=
    exists_affine_chart_system hD hc hL hV (v ≫ r)
  let o : Over l := Over.mk (𝟙 l)
  let p := schemeSpaceMap (coneLeg B S hS E cE o) ≫ b o
  have hp (j : Over l) : schemeSpaceMap (coneLeg B S hS E cE j) ≫ b j = p := by
    rw [← hb (Over.mkIdTerminal.from j), ← Category.assoc, schemeSpaceMap_π_comp]
  have hP : IsPullback t p (c.π.app l) (v ≫ r) := by
    have h := (ht o).flip.paste_horiz (hs o).flip
    rwa [show D.map o.hom = 𝟙 _ from D.map_id l, Category.comp_id, IsPullback.flip_iff] at h
  let u : schemeSpace cE.pt ⟶ P := sq.lift t (p ≫ v) (hP.w.trans (Category.assoc _ _ _).symm)
  have hu : u ≫ t₀ = t := sq.lift_fst _ _ _
  have hu' : u ≫ w₀ = p ≫ v := sq.lift_snd _ _ _
  refine ⟨E, cE, s, fun j ↦ b j ≫ v, u, hE, hcE,
    fun j ↦ (hs j).w.trans (Category.assoc _ _ _).symm, hsE, fun e ↦ ?_,
    fun j Q t' w hQ σ h h' ↦ ?_, ?_, fun j ↦ ?_, fun j ↦ by rw [hu]; exact ht j⟩
  · rw [← Category.assoc, hb e]
  · exact hv.of_isPullback (IsPullback.of_right (by rw [h]; exact hs j) h' hQ).flip
  · exact hv.of_isPullback (IsPullback.of_right (by rw [hu]; exact hP) hu' sq).flip
  · rw [← Category.assoc, hp, hu']

/-! ### Descent of equalities and of morphisms -/

section Descent

variable (hD : ∀ {i j : I} (e : i ⟶ j), IsAffineHom B S hS (D.map e).hom)
  (hc : IsLimit ((ObjectProperty.ι _).mapCone c))
  (hL : SiteContainsBaseChangeLimits B S hS (D ⋙ ObjectProperty.ι _)) {l : I}
  {R : AlgebraicSpaces B S hS} (hR : IsQuasiCompactSpace B S hS R.1) (r : R ⟶ D.obj l)
  {M N : Modules.{u, u} B S hS R.1 R.2} (hM : M.IsFinitePresentationOnSite)
  (hN : N.IsFinitePresentationOnSite)

include hD hc hL hR hM hN in
/-- Let `X = lim D`, let `r : R ⟶ D l` be a morphism from a quasi-compact algebraic space, and let
`x`, `y` be morphisms of finitely presented modules on `R`.  If the inverse images of `x` and `y`
agree on `X ×_{D l} R`, they agree on some `D j ×_{D l} R`. -/
theorem exists_forall_modulePullback_map_eq {x y : M ⟶ N}
    (h : ∀ (T : AlgebraicSpaces B S hS) (τ : T ⟶ c.pt) (w : T ⟶ R), τ ≫ c.π.app l = w ≫ r →
      (modulePullback B S hS w).map x = (modulePullback B S hS w).map y) :
    ∃ (j : I) (e : j ⟶ l), ∀ (T : AlgebraicSpaces B S hS) (τ : T ⟶ D.obj j) (w : T ⟶ R),
      τ ≫ D.map e = w ≫ r →
        (modulePullback B S hS w).map x = (modulePullback B S hS w).map y := by
  have sq := IsPullback.of_hasPullback (c.π.app l) r
  obtain ⟨E, cE, s, β, u, hE, ⟨hcE⟩, hs, -, hβ, hcov, -, hu, -⟩ :=
    exists_affine_covering_system hD hc hL hR sq
  let o : Over l := Over.mk (𝟙 l)
  obtain ⟨k, e, hk⟩ := exists_modulePullback_map_eq_of_isAffine B S hS E cE hE hcE o
    (isFinitePresentationOnSite_modulePullback B S hS (β o) M hM)
    (isFinitePresentationOnSite_modulePullback B S hS (β o) N hN)
    ((modulePullback_map_map_eq_iff _ _ (hu o)).2
      (h _ (u ≫ pullback.fst _ _) _ (by rw [Category.assoc, sq.w, Category.assoc])))
  rw [modulePullback_map_map_eq_iff _ _ (hβ e)] at hk
  refine ⟨k.left, k.hom, fun T τ w hw ↦ ?_⟩
  have sqk := IsPullback.of_hasPullback (D.map k.hom) r
  let σ := sqk.lift (s k) (β k) (hs k)
  let f := sqk.lift τ w hw
  have sqf := IsPullback.of_hasPullback σ f
  have hσ := hcov k sqk σ (sqk.lift_fst _ _ _) (sqk.lift_snd _ _ _)
  refine QuasiCoherentDescent.modulePullback_map_injective_of_isEtaleCovering B S hS
    (fun _ : Unit ↦ _) (fun _ ↦ pullback.snd σ f) (hσ.of_isPullback sqf) _ _ fun _ ↦ ?_
  have hf : pullback.fst σ f ≫ β k = pullback.snd σ f ≫ w := by
    rw [← sqk.lift_snd (s k) (β k) (hs k), ← sqk.lift_snd τ w hw, ← Category.assoc, sqf.w,
      Category.assoc]
  rw [modulePullback_map_map_eq_iff _ _ hf.symm, ← modulePullback_map_map_eq_iff _ _ rfl, hk]

include hD hc hL hM hN in
/-- Let `X = lim D`, let `s : U ⟶ D l` and `β : U ⟶ R` be morphisms from a quasi-compact algebraic
space that factor through a quasi-separated `Q` with `Q ⟶ D l` and `Q ⟶ R` jointly monomorphic, and
let `ψ` be a morphism of finitely presented modules on `U`.  If the restrictions of `ψ` along any
two points of `U` over a point of `X` and a point of `R` agree, then so do those over a point of
some `D j` and a point of `R`. -/
private theorem exists_forall_moduleHomRestrict_eq
    {U Q : AlgebraicSpaces B S hS} (hU : IsQuasiCompactSpace B S hS U.1)
    (hQ : IsAbsolutelyQuasiSeparated B S hS Q.1) {s : U ⟶ D.obj l} {β : U ⟶ R} {σ : U ⟶ Q}
    {p₁ : Q ⟶ D.obj l} {p₂ : Q ⟶ R} (h₁ : σ ≫ p₁ = s) (h₂ : σ ≫ p₂ = β)
    (ext : ∀ {T : AlgebraicSpaces B S hS} {f g : T ⟶ Q}, f ≫ p₁ = g ≫ p₁ → f ≫ p₂ = g ≫ p₂ → f = g)
    (ψ : (modulePullback B S hS β).obj M ⟶ (modulePullback B S hS β).obj N)
    (h : ∀ (T : AlgebraicSpaces B S hS) (τ : T ⟶ c.pt) (x y : T ⟶ U) (q : T ⟶ R) (hx : x ≫ β = q)
      (hy : y ≫ β = q), τ ≫ c.π.app l = x ≫ s → τ ≫ c.π.app l = y ≫ s →
        moduleHomRestrict x hx hx ψ = moduleHomRestrict y hy hy ψ) :
    ∃ (j : I) (e : j ⟶ l), ∀ (T : AlgebraicSpaces B S hS) (τ : T ⟶ D.obj j) (x y : T ⟶ U)
      (q : T ⟶ R) (hx : x ≫ β = q) (hy : y ≫ β = q), τ ≫ D.map e = x ≫ s → τ ≫ D.map e = y ≫ s →
        moduleHomRestrict x hx hx ψ = moduleHomRestrict y hy hy ψ := by
  obtain ⟨W, κ₁, κ₂, sq, hW, -⟩ := exists_isPullback σ σ
  have hκ {Z : AlgebraicSpaces B S hS} (f : Q ⟶ Z) : κ₂ ≫ σ ≫ f = κ₁ ≫ σ ≫ f := by
    rw [← Category.assoc, ← sq.w, Category.assoc]
  subst h₁ h₂
  obtain ⟨j, e, he⟩ := exists_forall_modulePullback_map_eq hD hc hL (hW hU hU hQ) (κ₁ ≫ σ ≫ p₁)
    (isFinitePresentationOnSite_modulePullback B S hS (κ₁ ≫ σ ≫ p₂) M hM)
    (isFinitePresentationOnSite_modulePullback B S hS (κ₁ ≫ σ ≫ p₂) N hN)
    (x := moduleHomRestrict κ₁ rfl rfl ψ) (y := moduleHomRestrict κ₂ (hκ p₂) (hκ p₂) ψ)
    fun T τ w hw ↦ (moduleHomRestrict_inj w rfl rfl).1 <| by
      rw [moduleHomRestrict_moduleHomRestrict κ₁ w rfl,
        moduleHomRestrict_moduleHomRestrict κ₂ w rfl]
      exact h T τ _ _ _ _ _ (by rw [hw, Category.assoc]) (by rw [hw, Category.assoc, hκ])
  refine ⟨j, e, fun T τ x y q hx hy hxs hys ↦ ?_⟩
  let w := sq.lift x y (ext (by rw [Category.assoc, Category.assoc, ← hxs, hys])
    (by rw [Category.assoc, Category.assoc, hx, hy]))
  have hx' : w ≫ κ₁ = x := sq.lift_fst _ _ _
  have hy' : w ≫ κ₂ = y := sq.lift_snd _ _ _
  have hw : w ≫ κ₁ ≫ σ ≫ p₂ = q := by rw [← Category.assoc, hx', hx]
  have := (moduleHomRestrict_inj w hw hw).2 (he T τ w (by rw [hxs, ← hx', Category.assoc]))
  rwa [moduleHomRestrict_moduleHomRestrict κ₁ w hx',
    moduleHomRestrict_moduleHomRestrict κ₂ w hy'] at this

omit [IsCofiltered I] in
/-- Let `ψ` on `U` and `φ` on `P` be morphisms with equal restrictions to `W = X ×_{Y} U`.  Then
their restrictions along points `x` of `U` and `z` of `P` that come from one point of `W` agree. -/
private theorem moduleHomRestrict_eq_of_isPullback {W U X Y P T : AlgebraicSpaces B S hS}
    {f : X ⟶ Y} {s : U ⟶ Y} {β : U ⟶ R} {u : W ⟶ P} {t₀ : P ⟶ X} {w₀ : P ⟶ R} {π : W ⟶ U}
    (ht : IsPullback (u ≫ t₀) π f s) (hu : π ≫ β = u ≫ w₀)
    {ψ : (modulePullback B S hS β).obj M ⟶ (modulePullback B S hS β).obj N}
    {φ : (modulePullback B S hS w₀).obj M ⟶ (modulePullback B S hS w₀).obj N}
    (hψ : moduleHomRestrict π hu hu ψ = moduleHomRestrict u rfl rfl φ)
    (ext : ∀ {T : AlgebraicSpaces B S hS} {f g : T ⟶ P}, f ≫ t₀ = g ≫ t₀ → f ≫ w₀ = g ≫ w₀ → f = g)
    {z : T ⟶ P} {τ : T ⟶ X} {q : T ⟶ R} (hz : z ≫ t₀ = τ) (hz' : z ≫ w₀ = q) {x : T ⟶ U}
    (hx : x ≫ β = q) (hxs : τ ≫ f = x ≫ s) :
    moduleHomRestrict x hx hx ψ = moduleHomRestrict z hz' hz' φ := by
  have ha : ht.lift τ x hxs ≫ π = x := ht.lift_snd _ _ _
  have hau : ht.lift τ x hxs ≫ u ≫ w₀ = q := by rw [← hu, ← Category.assoc, ha, hx]
  have hz₀ : ht.lift τ x hxs ≫ u = z := ext (by rw [Category.assoc, ht.lift_fst, hz])
    (by rw [Category.assoc, hau, hz'])
  rw [← moduleHomRestrict_moduleHomRestrict π _ ha hu hu hau hau, hψ,
    moduleHomRestrict_moduleHomRestrict u _ hz₀]

include hD hc hL hM hN in
/-- In the situation of `exists_affine_covering_system`, let `φ` be a morphism on `P = X ×_{D l} R`
between finitely presented modules from `R`.  For some `j` there is a morphism on `E j` with the
same restriction to `lim E` as `φ`, whose restrictions along two points of `E j` with one image in
`D j ×_{D l} R` agree. -/
private theorem exists_morphism_on_chart
    (hQs : ∀ i, IsAbsolutelyQuasiSeparated B S hS (D.obj i).1)
    (hRqs : IsAbsolutelyQuasiSeparated B S hS R.1) {P : AlgebraicSpaces B S hS} {t₀ : P ⟶ c.pt}
    {w₀ : P ⟶ R} (sq : IsPullback t₀ w₀ (c.π.app l) r) {E : Over l ⥤ BigFppfOver B S hS}
    {cE : Cone E} {s : ∀ j, schemeSpace (E.obj j) ⟶ D.obj j.left}
    {β : ∀ j, schemeSpace (E.obj j) ⟶ R} {u : schemeSpace cE.pt ⟶ P}
    (hE : ∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj (E.obj j)))
    (hcE : IsLimit ((BigFppfOver.toScheme B S hS).mapCone cE))
    (hs : ∀ j, s j ≫ D.map j.hom = β j ≫ r)
    (hsE : ∀ {j k} (e : j ⟶ k), schemeSpaceMap (E.map e) ≫ s k = s j ≫ D.map e.left)
    (hβ : ∀ {j k} (e : j ⟶ k), schemeSpaceMap (E.map e) ≫ β k = β j)
    (hu : ∀ j, schemeSpaceMap (coneLeg B S hS E cE j) ≫ β j = u ≫ w₀)
    (ht : ∀ j, IsPullback (u ≫ t₀) (schemeSpaceMap (coneLeg B S hS E cE j)) (c.π.app j.left) (s j))
    (φ : (modulePullback B S hS w₀).obj M ⟶ (modulePullback B S hS w₀).obj N) :
    ∃ (j : Over l) (ψ : (modulePullback B S hS (β j)).obj M ⟶ (modulePullback B S hS (β j)).obj N),
      moduleHomRestrict (schemeSpaceMap (coneLeg B S hS E cE j)) (hu j) (hu j) ψ =
          moduleHomRestrict u rfl rfl φ ∧
        ∀ (T : AlgebraicSpaces B S hS) (x y : T ⟶ schemeSpace (E.obj j)) (q : T ⟶ R)
          (hx : x ≫ β j = q) (hy : y ≫ β j = q), x ≫ s j = y ≫ s j →
            moduleHomRestrict x hx hx ψ = moduleHomRestrict y hy hy ψ := by
  obtain ⟨k, ψ, hψ⟩ := exists_moduleHomRestrict_eq_of_isAffine_over B S hS E cE hE hcE β hβ hM hN
    hu (moduleHomRestrict u rfl rfl φ)
  obtain ⟨Q, _, _, sqQ, -, hQ⟩ := exists_isPullback (D.map k.hom) r
  obtain ⟨j, e, he⟩ := exists_forall_moduleHomRestrict_eq hD hc hL hM hN
    (isQuasiCompactSpace_yoneda_of_isAffine B S hS _ (hE k)) (hQ (hQs k.left) hRqs)
    (sqQ.lift_fst (s k) (β k) (hs k)) (sqQ.lift_snd _ _ _) sqQ.hom_ext ψ
    fun T τ x y q hx hy hxs hys ↦ by
      have hq : τ ≫ c.π.app l = q ≫ r := by
        rw [← c.w k.hom, ← Category.assoc, hxs, Category.assoc, hs k, ← hx, Category.assoc]
      have key {x : T ⟶ schemeSpace (E.obj k)} (hx : x ≫ β k = q)
          (hxs : τ ≫ c.π.app k.left = x ≫ s k) :=
        moduleHomRestrict_eq_of_isPullback (ht k) (hu k) hψ sq.hom_ext
          (sq.lift_fst τ q hq) (sq.lift_snd τ q hq) hx hxs
      rw [key hx hxs, key hy hys]
  let e' : Over.mk (e ≫ k.hom) ⟶ k := Over.homMk e
  have hs' : schemeSpaceMap (E.map e') ≫ s k = s (Over.mk (e ≫ k.hom)) ≫ D.map e := hsE e'
  refine ⟨_, moduleHomRestrict (schemeSpaceMap (E.map e')) (hβ e') (hβ e') ψ, ?_,
    fun T x y q hx hy hxy ↦ ?_⟩
  · rw [moduleHomRestrict_moduleHomRestrict _ _ (schemeSpaceMap_π_comp B S hS E cE e'), hψ]
  · rw [moduleHomRestrict_moduleHomRestrict _ x rfl, moduleHomRestrict_moduleHomRestrict _ y rfl]
    exact he T (x ≫ s _) _ _ q _ _ (by rw [Category.assoc, Category.assoc, hs'])
      (by rw [hxy, Category.assoc, Category.assoc, hs'])

include hD hc hL hR hM hN in
/-- Let `X = lim D` be a limit of quasi-separated algebraic spaces and `r : R ⟶ D l` a morphism from
a quasi-compact and quasi-separated algebraic space.  A morphism `φ` between the inverse images to
`X ×_{D l} R` of finitely presented modules on `R` is, for some `j`, the restriction of a morphism
between their inverse images to `D j ×_{D l} R`. -/
theorem exists_moduleHomRestrict_eq_of_isPullback
    (hQs : ∀ i, IsAbsolutelyQuasiSeparated B S hS (D.obj i).1)
    (hRqs : IsAbsolutelyQuasiSeparated B S hS R.1) {P : AlgebraicSpaces B S hS} {t₀ : P ⟶ c.pt}
    {w₀ : P ⟶ R} (sq : IsPullback t₀ w₀ (c.π.app l) r)
    (φ : (modulePullback B S hS w₀).obj M ⟶ (modulePullback B S hS w₀).obj N) :
    ∃ (j : I) (e : j ⟶ l), ∀ (Q : AlgebraicSpaces B S hS) (t : Q ⟶ D.obj j) (w : Q ⟶ R),
      IsPullback t w (D.map e) r →
        ∃ ψ : (modulePullback B S hS w).obj M ⟶ (modulePullback B S hS w).obj N,
          ∀ (a : P ⟶ Q) (ha : a ≫ w = w₀), a ≫ t = t₀ ≫ c.π.app j →
            moduleHomRestrict a ha ha ψ = φ := by
  obtain ⟨E, cE, s, β, u, hE, ⟨hcE⟩, hs, hsE, hβ, hcov, hu, huw, ht⟩ :=
    exists_affine_covering_system hD hc hL hR sq
  obtain ⟨j, ψ, hψ, hψ'⟩ :=
    exists_morphism_on_chart hD hc hL r hM hN hQs hRqs sq hE hcE hs hsE hβ huw ht φ
  let π := schemeSpaceMap (coneLeg B S hS E cE j)
  refine ⟨j.left, j.hom, fun Q t w hQ ↦ ?_⟩
  let σ : schemeSpace (E.obj j) ⟶ Q := hQ.lift (s j) (β j) (hs j)
  have hσt : σ ≫ t = s j := hQ.lift_fst _ _ _
  have hσw : σ ≫ w = β j := hQ.lift_snd _ _ _
  obtain ⟨χ, hχ⟩ := exists_moduleHomRestrict_eq
    (hcov j hQ σ hσt hσw) hσw hσw ψ
    fun T x y q q' hx hx' hy hy' hxy ↦ by
      obtain rfl : q = q' := hx.symm.trans hx'
      exact hψ' T x y q hx hy (by rw [← hσt, ← Category.assoc, hxy, Category.assoc])
  refine ⟨χ, fun a ha ha' ↦ moduleHomRestrict_injective hu rfl rfl ?_⟩
  have h : u ≫ a = π ≫ σ := hQ.hom_ext
    (by rw [Category.assoc, ha', ← Category.assoc, (ht j).w, Category.assoc, hσt])
    (by rw [Category.assoc, ha, Category.assoc, hσw, huw j])
  rw [moduleHomRestrict_moduleHomRestrict a u h,
    ← moduleHomRestrict_moduleHomRestrict σ π rfl hσw hσw (huw j) (huw j), hχ, hψ]

end Descent

end AlgebraicGeometry.Space

end
