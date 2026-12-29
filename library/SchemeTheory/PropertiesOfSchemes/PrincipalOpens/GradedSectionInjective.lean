/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/PrincipalOpens/GradedSectionInjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.Category.ModuleCat.Sheaf.NonvanishingSections.DegreeZeroLocalizationLift
public import Preliminaries.ModulesOnSites.Sheaf.NonvanishingSections.TensorRestriction
public import SchemeTheory.PropertiesOfSchemes.Category.ModuleCat.Sheaf.NonvanishingSections.LocalizationMap
public import SchemeTheory.PropertiesOfSchemes.ModuleSectionExtension.Localization
public import SchemeTheory.PropertiesOfSchemes.PrincipalOpens.GradedSectionsCore
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import SchemeTheory.PropertiesOfSchemes.InvertibleRankOneScheme.Basic
public import SchemeTheory.Divisors.NormAmple.Nonvanishing
public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic
public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Basic
public import Preliminaries.CohomologyOfSheaves.NormInvertible.Generators
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Converse
public import Preliminaries.Tags.StacksAttribute

/-!
# The localized graded section map on a nonvanishing open

Let `X` be a quasi-compact scheme, let `L` be an invertible `𝒪_X`-module with global section `s`
and nonvanishing open `X_s`, and let `ℱ` be a quasi-coherent `𝒪_X`-module. This file proves that
the comparison map of [Stacks, Tag 0B5L](https://stacks.math.columbia.edu/tag/0B5L)
`(⨁_n Γ(X, ℱ ⊗ L^{⊗ n}))_{(s)} ⟶ Γ(X_s, ℱ|_{X_s})`
is injective -- **part (1) of [Stacks, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)** --
and, for `X` moreover quasi-separated, bijective -- **part (2) of the same tag**.

## Main results

* `DCAG.SheafOfModules.twistSectionByPower`: multiplication of a twisted section over an open
  by a power of `s`, raising the twist.
* `DCAG.SheafOfModules.HasTwistedChartExtension` and
  `DCAG.SheafOfModules.HasTwistedCompactAnnihilation`: the two chart-local steps of the proof
  of part (2), named as properties of the data.
* `DCAG.SheafOfModules.hasTwistedCompactAnnihilation`: **part (1) over a quasi-compact open**,
  the second of those two properties, proved.

## Implementation notes

The argument is the one in the source. A degree-zero fraction is a twisted global section `m` of
`ℱ ⊗ L^{⊗ n}` over `sⁿ`; since `sⁿ` generates `L^{⊗ n}` on `X_s`, dividing by it is the additive
equivalence `Γ(ℱ, X_s) ≃+ Γ(ℱ ⊗ L^{⊗ n}, X_s)` of
`DCAG.SheafOfModules.exists_tensorBasisAt`, so the fraction dies exactly when `m|_{X_s}` does.
Near a point choose an affine open `W` inside an open where `L` has a frame and an open where
`L^{⊗ n}` is trivial; the frame turns `s|_W` into `r · g` and identifies `X_s ∩ W` with
`X.basicOpen r`, the trivialization turns `m|_W` into a section of `ℱ` over `W`, and over an
affine open a section of a quasi-coherent module vanishing on a basic open is killed by a power of
its equation (Tag 01I9). Finally a power of `s` restricted to `W` is divisible by the matching
power of `r`, so the local annihilation passes to the graded action of Tag 01CV; raising the
exponent only multiplies by a further power of `s`, so on a quasi-compact space one exponent works
at every point of a finite cover and the sheaf condition assembles the vanishing.

Part (2) adds surjectivity. Over a chart on which `L` is trivialized a section `t` on `X_s` is,
by Tag 01P7, the fraction of a twisted section of `ℱ ⊗ L^{⊗ N}` by `sᴺ` for every large `N`, and
quasi-compactness of `X` makes one exponent `e` serve a finite cover by such charts. The chart
sections need not agree on a pairwise overlap, but that overlap is quasi-compact because `X` is
quasi-separated, so part (1) there forces agreement after multiplication by `s^{e'}` for one
exponent `e'`; the sheaf condition glues the multiplied sections to a global twisted section of
degree `e + e'` whose fraction by `s^{e + e'}` is `t`. The two chart-local steps are named as
properties of the data, `DCAG.SheafOfModules.HasTwistedChartExtension` and
`DCAG.SheafOfModules.HasTwistedCompactAnnihilation`: each speaks of a single open, neither
mentions the comparison map, and both are results of the source -- Tag 01P7 on an affine chart
trivializing `L`, and part (1) of this tag over a quasi-compact open. **Both are proved here**,
so part (2) carries no hypothesis of its own.

For `DCAG.SheafOfModules.hasTwistedCompactAnnihilation`: on an affine chart inside opens
trivializing `L` and `L^{⊗ n}` the difference of the two sections is killed by a power of the
local equation `r` of `s` (Tag 01I9 for a quasi-coherent module), the matching power of `s` is
divisible by that power of `r`, and quasi-compactness of the open makes one exponent serve a
finite cover, so the sheaf condition identifies the multiplied sections.

For `DCAG.SheafOfModules.hasTwistedChartExtension`: on an affine chart `A` inside an open
where `L` has a frame, the frame identifies `A ⊓ X_s` with `X.basicOpen r`, Tag 01P7 for a
quasi-coherent module extends `rᵉ · t|` to a section `c` over `A`, and `r^{N-e} · c` tensored
with the `N`-th divided power `qᴺ` of `s` on the chart -- the section with `sᴺ|_A = rᴺ · qᴺ` --
is the required twisted section, because over the basic open `rᴺ · t| = r^{N-e} · c|`.

The finite cover, the two uniform exponents, the overlap comparison, the gluing and the fraction
are proved here.

## References

* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 0B5L](https://stacks.math.columbia.edu/tag/0B5L)
* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks Project, Tag 01P7](https://stacks.math.columbia.edu/tag/01P7)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public noncomputable section

namespace DCAG.SheafOfModules

open CategoryTheory _root_.AlgebraicGeometry TopologicalSpace Opposite DirectSum Limits
open scoped _root_.TensorProduct

universe u

attribute [local implicit_reducible] _root_.SheafOfModules.forget
  PresheafOfModules.restrictScalars

section TwistedSectionAnnihilator

attribute [-instance] CategoryTheory.GrothendieckTopology.IsLocalSite.toHasLimitsOfShape

attribute [local implicit_reducible] ModuleCat.restrictScalars
  ModuleCat.RestrictScalars.obj' TensorSheafification.structureSheaf
  DCAG.SheafOfModules.Tensor.ringSheaf

attribute [local instance] monoidalCategoryPresheafOfModules symmetricCategoryPresheafOfModules

open MonoidalCategory

variable (X : Scheme.{u})
  (L : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L]

attribute [local instance] DCAG.SheafOfModules.tensorRightEquiv DCAG.SchemeModulesSpelling.sectionRingGradedRing DCAG.SchemeModulesSpelling.sectionRingGradingGradedRing

variable (H : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))

/-! ### The local annihilator on a trivializing affine open -/

attribute [local instance] moduleOfSections

/-- **A uniform annihilator for a twisted section of a quasi-coherent module, locally.** Over an
affine open `U` contained in an open trivializing `P`, a section of `A ⊗ P` restricting to zero on
`X.basicOpen r` is annihilated by one power of `r`. -/
private lemma exists_pow_smul_tensorSection_eq_zero
    {Y : Scheme.{u}} {A P : Y.Modules} [A.IsQuasicoherent]
    {U V : Y.Opens} (hU : IsAffineOpen U) (hUV : U ≤ V)
    (e : P.over V ≅ _root_.SheafOfModules.unit
      ((structureSheafRing Y.toRingedSpace).over V)) (r : Γ(Y, U))
    (t : ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing Y),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing Y)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf Y))⟩).obj (A)).obj (P))).val.obj
      (op U))
    (ht : ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing Y),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing Y)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf Y))⟩).obj (A)).obj (P))).val.map
        (homOfLE (Y.basicOpen_le r)).op t = 0) :
    ∃ N : ℕ, r ^ N • t = 0 := by
  let E := tensorOverUnitIso A P V e
  let B := op (Over.mk (homOfLE hUV))
  let a : A.val.obj (op U) := E.hom.val.app B t
  have ha : A.val.map (homOfLE (Y.basicOpen_le r)).op a = 0 := by
    have hn := PresheafOfModules.naturality_apply E.hom.val
      (op (Over.homMk (homOfLE (Y.basicOpen_le r)) :
        Over.mk (homOfLE ((Y.basicOpen_le r).trans hUV)) ⟶ Over.mk (homOfLE hUV))) t
    refine hn.symm.trans ?_
    refine Eq.trans (congrArg
      ((E.hom.val.app (op (Over.mk (homOfLE ((Y.basicOpen_le r).trans hUV))))).hom) ht) ?_
    exact map_zero _
  obtain ⟨N, hN⟩ := DCAG.ModuleSectionExtension.exists_pow_smul_eq_zero A hU r a ha
  have hiso : IsIso (E.hom.val.app B) :=
    ((PresheafOfModules.evaluation _ B).mapIso
      ((_root_.SheafOfModules.forget _).mapIso E)).isIso_hom
  have h1 := (LinearMap.map_smul ((E.hom.val.app B)).hom (r ^ N) t).trans hN
  exact ⟨N, (ConcreteCategory.bijective_of_isIso (E.hom.val.app B)).injective
    (h1.trans (map_zero _).symm)⟩

/-- **The affine chart on which a local statement about a twisted section is proved.** Around
every point there is an affine open `W` inside a given neighbourhood `Z` of the point, contained
in an open `V` on which `L^{⊗ n}` is isomorphic to the structure sheaf, and carrying a local
equation for `s`: a frame of `L` over `W` writes `s|_W = r · l`, and `X.basicOpen r` lies inside
the open where `s` does not vanish.

Stated separately from the statements that use it for the reason recorded on
`DCAG.SheafOfModules.map_basicOpen_map_terminal_eq_zero`: heartbeats are counted cumulatively
over a declaration, and choosing this chart is what those statements have no budget left for. No
tensor product of a quasi-coherent module occurs here, only the twist itself. -/
private theorem exists_isAffineOpen_localEquation_and_trivialization (n : ℕ) (s : L.sections)
    {x : X} (Z : X.Opens) (hxZ : x ∈ Z) :
    ∃ (W V : X.Opens) (r : (sectionSiteRing X).obj (op W)) (l : L.val.obj (op W)),
      x ∈ W ∧ IsAffineOpen W ∧ W ≤ Z ∧ W ≤ V ∧ s.eval (op W) = r • l ∧
        X.basicOpen r ≤ nonvanishingOpen L s ∧
        Nonempty ((TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X)
            L (n : ℤ)).over V ≅
          _root_.SheafOfModules.unit ((structureSheafRing X.toRingedSpace).over V)) := by
  obtain ⟨W₀, hxW₀, b₀, hb₀⟩ := exists_bijective_smul_of_isInvertible L x
  have hPinv : IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property
      (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ)) :=
    TensorPower.isInvertible_tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ)
  obtain ⟨V, hxV, ⟨eP⟩⟩ := exists_mem_over_iso_unit
    (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ)) x
  obtain ⟨W, hWaff, hxW, hWsub⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ W₀ ⊓ V ⊓ Z from ⟨⟨hxW₀, hxV⟩, hxZ⟩)
  have hWW₀ : W ≤ W₀ := fun z hz => (hWsub hz).1.1
  have hWV : W ≤ V := fun z hz => (hWsub hz).1.2
  have hWZ : W ≤ Z := fun z hz => (hWsub hz).2
  obtain ⟨r, l, hs, hr⟩ := exists_scalar_section_of_generator L s
    (generatorRestrict L hWW₀ ⟨b₀, hb₀⟩)
  exact ⟨W, V, r, l, hxW, hWaff, hWZ, hWV, hs, hr, ⟨eP⟩⟩

end TwistedSectionAnnihilator

section GradedSectionLocalization

attribute [-instance] CategoryTheory.GrothendieckTopology.IsLocalSite.toHasLimitsOfShape

attribute [local implicit_reducible] ModuleCat.restrictScalars
  ModuleCat.RestrictScalars.obj' TensorSheafification.structureSheaf
  DCAG.SheafOfModules.Tensor.ringSheaf

variable (X : Scheme.{u})
  (L : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L]

attribute [local instance] DCAG.SheafOfModules.tensorRightEquiv DCAG.SchemeModulesSpelling.sectionRingGradedRing DCAG.SchemeModulesSpelling.sectionRingGradingGradedRing

variable (H : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))

/- The degree-zero homogeneous localization of the section ring acts on the localization of the
graded section module through its embedding into the full localization. Mathlib keeps this
`Module.compHom` action out of instance search, and `sectionAtNonvanishingOpen` is a submodule
over it, so it has to be in scope for that submodule's additive structure to be found at all; it
is the very instance under which Tag 0B5L was stated. -/

variable (F : X.Modules)

/-! ### Part (2): bijectivity on a quasi-compact and quasi-separated scheme -/

/-- Composing two restriction maps of a sheaf of modules is restriction along the composite.

Stated for a sheaf of modules over an arbitrary sheaf of rings on the space for the reason
recorded on `DCAG.SheafOfModules.map_basicOpen_map_terminal_eq_zero`: the modules this and the
three statements after it are used at are tensor products, whose coefficient ring sheaf is the
second of the two spellings of the structure sheaf, and identifying the spellings at each of the
many points of use is what exhausts the heartbeat budget of the twisted statements below. -/
private theorem module_map_comp
    {R : Sheaf (Opens.grothendieckTopology X.toRingedSpace.carrier) RingCat.{u}}
    (M : SheafOfModules.{u} R)
    {U V W : Opens X.toRingedSpace} (f : U ⟶ V) (g : V ⟶ W) (m : M.val.obj (op W)) :
    M.val.presheaf.map f.op (M.val.presheaf.map g.op m) =
      M.val.presheaf.map (g.op ≫ f.op) m :=
  (ConcreteCategory.comp_apply (M.val.presheaf.map g.op) (M.val.presheaf.map f.op) m).symm.trans
    (congrArg (fun k => k m) (M.val.presheaf.map_comp g.op f.op)).symm

/-- Restricting twice along inclusions of opens is restricting once. -/
private theorem res_comp
    {R : Sheaf (Opens.grothendieckTopology X.toRingedSpace.carrier) RingCat.{u}}
    (M : SheafOfModules.{u} R)
    {U₁ U₂ U₃ : Opens X.toRingedSpace} (h₁₂ : U₂ ≤ U₁) (h₂₃ : U₃ ≤ U₂)
    (m : M.val.obj (op U₁)) :
    M.val.map (homOfLE h₂₃).op (M.val.map (homOfLE h₁₂).op m) =
      M.val.map (homOfLE (h₂₃.trans h₁₂)).op m :=
  (module_map_comp X M (homOfLE h₂₃) (homOfLE h₁₂) m).trans
    (congrArg (fun φ => M.val.presheaf.map φ m) (Subsingleton.elim _ _))

/-- **Restriction is independent of the chain it is read along.** Restricting from `U₁` down to
`U₃` through an intermediate open `U₂` is restricting through any other intermediate open `V`:
both are the restriction along `U₃ ≤ U₁`.

This is the step at which a twisted section over a chart and the same section read over the part
of the nonvanishing open inside the ambient open are identified, and it is the costliest
unification of the chart statements below; carrying it out here, at a variable sheaf of modules
where no tensor product occurs, is what keeps those statements inside the heartbeat budget. -/
private theorem res_eq_res
    {R : Sheaf (Opens.grothendieckTopology X.toRingedSpace.carrier) RingCat.{u}}
    (M : SheafOfModules.{u} R)
    {U₁ U₂ U₃ V : Opens X.toRingedSpace} (h₁₂ : U₂ ≤ U₁) (h₂₃ : U₃ ≤ U₂)
    (k₁ : V ≤ U₁) (k₂ : U₃ ≤ V) (m : M.val.obj (op U₁)) :
    M.val.map (homOfLE h₂₃).op (M.val.map (homOfLE h₁₂).op m) =
      M.val.map (homOfLE k₂).op (M.val.map (homOfLE k₁).op m) :=
  (res_comp X M h₁₂ h₂₃ m).trans (res_comp X M k₁ k₂ m).symm

/-- **A difference of sections agreeing on an open dies on any open inside it.** If `a` and `b`
agree on `V ≤ U₁` and `r` is a section over `U₂ ≤ U₁` whose basic open lies in `V`, then the
difference of the restrictions of `a` and `b` to `U₂` vanishes on `X.basicOpen r`, which is the
shape the affine annihilator consumes. -/
private theorem map_basicOpen_map_sub_eq_zero
    {R : Sheaf (Opens.grothendieckTopology X.toRingedSpace.carrier) RingCat.{u}}
    (M : SheafOfModules.{u} R)
    {U₁ U₂ V : Opens X.toRingedSpace} (h₂ : U₂ ≤ U₁) (k : V ≤ U₁)
    (r : (sectionSiteRing X).obj (op U₂)) (hbk : X.basicOpen r ≤ V)
    (a b : M.val.obj (op U₁))
    (hab : M.val.map (homOfLE k).op a = M.val.map (homOfLE k).op b) :
    M.val.map (homOfLE (X.basicOpen_le r)).op
        (M.val.map (homOfLE h₂).op a - M.val.map (homOfLE h₂).op b) = 0 := by
  rw [map_sub, res_eq_res X M h₂ (X.basicOpen_le r) k hbk a,
    res_eq_res X M h₂ (X.basicOpen_le r) k hbk b, hab, sub_self]

/-- Restricting a global section to an open and then further is one restriction. -/
private theorem res_terminal_comp
    {R : Sheaf (Opens.grothendieckTopology X.toRingedSpace.carrier) RingCat.{u}}
    (M : SheafOfModules.{u} R)
    {U₁ U₂ : Opens X.toRingedSpace} (h : U₂ ≤ U₁)
    (m : M.val.obj (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace)))) :
    M.val.map (homOfLE h).op (M.val.map (terminal.from U₁).op m) =
      M.val.map (terminal.from U₂).op m :=
  (module_map_comp X M (homOfLE h) (terminal.from U₁) m).trans
    (congrArg (fun φ => M.val.presheaf.map φ m) (Subsingleton.elim _ _))

/-- The section of `H ⊗ L^{⊗ n}` cut out by a section of `H` and a section of the tensor power
is natural in the open. -/
private theorem tensorSectionAtOpen_res (n : ℕ)
    {U V : Opens X.toRingedSpace} (hVU : V ≤ U) (t : H.val.obj (op U))
    (q : (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L
      (n : ℤ)).val.obj (op U)) :
    ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf X))⟩).obj (H)).obj ((TensorPower.tensorPower (sectionSiteRing X)
        (sectionSiteSheaf X) L (n : ℤ))))).val.map
        (homOfLE hVU).op (tensorSectionAtOpen X L H U n t q) =
      tensorSectionAtOpen X L H V n (H.val.map (homOfLE hVU).op t)
        ((TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ)).val.map
          (homOfLE hVU).op q) :=
  tensorSectionsAt_restrict X H
    (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ))
    (homOfLE hVU).op t q

/-- **A divided power of `s` on a chart moves across the tensor.** If the restriction of `sᴺ` to
an open is `rᴺ` times a section `q` of the `N`-th tensor power there, then tensoring with that
restriction is tensoring `rᴺ · (-)` with `q`.

Stated for a variable sheaf of modules so that the module it is used at -- again a tensor product
whose spelling runs to two lines -- occurs once rather than four times inside the chart statement
below, whose heartbeat budget is exhausted in total rather than at any single step. -/
private theorem tensorSectionAtOpen_map_terminal_sectionPower
    (A : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) (s : L.sections)
    {U : Opens X.toRingedSpace} (N : ℕ) (r : (sectionSiteRing X).obj (op U))
    (q : (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L
      (N : ℤ)).val.obj (op U))
    (hq : (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (N : ℤ)).val.map
      (terminal.from U).op (sectionPower X L s N) = r ^ N • q)
    (c : A.val.obj (op U)) :
    tensorSectionAtOpen X L A U N c
        ((TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (N : ℤ)).val.map
          (terminal.from U).op (sectionPower X L s N)) =
      tensorSectionAtOpen X L A U N (r ^ N • c) q := by
  rw [hq]
  exact (tensorSectionsAt_smul_comm X A
    (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (N : ℤ))
    (op U) (r ^ N) c q).symm

/-- Two sections of a sheaf of modules over an open agreeing on a cover of it are equal. -/
private theorem sections_eq_of_open_cover
    {R : Sheaf (Opens.grothendieckTopology X.toRingedSpace.carrier) RingCat.{u}}
    (M : SheafOfModules.{u} R)
    (W : Opens X.toRingedSpace) {ι : Type*} (V : ι → Opens X.toRingedSpace)
    (hV : ∀ i, V i ≤ W) (hcover : ∀ x : X, x ∈ W → ∃ i, x ∈ V i)
    (a b : M.val.obj (op W))
    (h : ∀ i, M.val.map (homOfLE (hV i)).op a = M.val.map (homOfLE (hV i)).op b) : a = b := by
  apply TopCat.Presheaf.IsSheaf.section_ext (U := op W) M.isSheaf
  intro x hx
  obtain ⟨i, hxi⟩ := hcover x hx
  exact ⟨V i, hV i, hxi, h i⟩

/-- The coherence isomorphism `(H ⊗ L^{⊗ n}) ⊗ L^{⊗ m} ≅ H ⊗ L^{⊗ (n + m)}`: the associativity
constraint followed by the multiplication of tensor powers. -/
noncomputable def twistedPowerAddIso (n m : ℕ) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf X))⟩).obj (((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing
        X), Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf X))⟩).obj (H)).obj ((TensorPower.tensorPower (sectionSiteRing X)
        (sectionSiteSheaf X) L (n : ℤ))))))).obj ((TensorPower.tensorPower (sectionSiteRing X)
        (sectionSiteSheaf X) L (m : ℤ)))) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
          Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
          ((sectionSiteSheaf X))⟩).obj (H)).obj ((TensorPower.tensorPower (sectionSiteRing X)
          (sectionSiteSheaf X) L
          ((n + m : ℕ) : ℤ)))) :=
  Invertible.tensorProductAssociator (sectionSiteRing X) (sectionSiteSheaf X) H
      (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ))
      (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (m : ℤ)) ≪≫
    Invertible.tensorProductIso (sectionSiteRing X) (sectionSiteSheaf X) (Iso.refl H)
      (TensorPower.coherentMulIso (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ) (m : ℤ) ≪≫
        TensorPower.tensorPowerReindex (sectionSiteRing X) (sectionSiteSheaf X) L
          (Int.natCast_add n m).symm)

/-- **Multiplication of a twisted section by a power of `s`.** A section of `H ⊗ L^{⊗ n}` over an
open is tensored with the restriction of `s ^ m` and the product read in `H ⊗ L^{⊗ (n + m)}`. -/
noncomputable def twistSectionByPower (s : L.sections) (n m : ℕ)
    (U : Opens X.toRingedSpace)
    (a : ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf X))⟩).obj (H)).obj ((TensorPower.tensorPower (sectionSiteRing X)
        (sectionSiteSheaf X) L
        (n : ℤ))))).val.obj (op U)) :
    ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf X))⟩).obj (H)).obj ((TensorPower.tensorPower (sectionSiteRing X)
        (sectionSiteSheaf X) L
        ((n + m : ℕ) : ℤ))))).val.obj (op U) :=
  (twistedPowerAddIso X L H n m).hom.val.app (op U)
    (tensorSectionAtOpen X L
      ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
          Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
          ((sectionSiteSheaf X))⟩).obj (H)).obj ((TensorPower.tensorPower (sectionSiteRing X)
          (sectionSiteSheaf X) L (n : ℤ))))) U m a
      ((TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (m : ℤ)).val.map
        (terminal.from U).op (sectionPower X L s m)))

/-- The section of `H ⊗ L^{⊗ n}` cut out by a pair of sections, read through the spelling
`DCAG.SheafOfModules.tensorSectionsAt` that the coherence lemmas are stated at. -/
private theorem tensorSectionAtOpen_eq_tensorSectionsAt
    (A : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (U : Opens X.toRingedSpace) (m : ℕ) (t : A.val.obj (op U))
    (q : (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L
      (m : ℤ)).val.obj (op U)) :
    tensorSectionAtOpen X L A U m t q =
      tensorSectionsAt (sectionSiteRing X) (sectionSiteSheaf X) (op U) A
        (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (m : ℤ)) t q :=
  rfl

/-- Multiplying by a power of `s` commutes with restriction to a smaller open. -/
private theorem twistSectionByPower_res (s : L.sections) (n m : ℕ)
    {U V : Opens X.toRingedSpace} (hVU : V ≤ U)
    (a : ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf X))⟩).obj (H)).obj ((TensorPower.tensorPower (sectionSiteRing X)
        (sectionSiteSheaf X) L
        (n : ℤ))))).val.obj (op U)) :
    ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf X))⟩).obj (H)).obj ((TensorPower.tensorPower (sectionSiteRing X)
        (sectionSiteSheaf X) L
        ((n + m : ℕ) : ℤ))))).val.map (homOfLE hVU).op
        (twistSectionByPower X L H s n m U a) =
      twistSectionByPower X L H s n m V
        (((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
            Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
            ((sectionSiteSheaf X))⟩).obj (H)).obj ((TensorPower.tensorPower (sectionSiteRing X)
            (sectionSiteSheaf X) L
            (n : ℤ))))).val.map (homOfLE hVU).op a) := by
  have hq := res_terminal_comp X
    (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (m : ℤ)) hVU
    (sectionPower X L s m)
  have hres := tensorSectionAtOpen_res X L
    ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf X))⟩).obj (H)).obj ((TensorPower.tensorPower (sectionSiteRing X)
        (sectionSiteSheaf X) L (n : ℤ))))) m hVU a
    ((TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (m : ℤ)).val.map
      (terminal.from U).op (sectionPower X L s m))
  unfold twistSectionByPower
  refine Eq.trans (PresheafOfModules.naturality_apply
    (twistedPowerAddIso X L H n m).hom.val (homOfLE hVU).op
    (tensorSectionAtOpen X L
      ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
          Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
          ((sectionSiteSheaf X))⟩).obj (H)).obj ((TensorPower.tensorPower (sectionSiteRing X)
          (sectionSiteSheaf X) L (n : ℤ))))) U m a
      ((TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (m : ℤ)).val.map
        (terminal.from U).op (sectionPower X L s m)))).symm ?_
  rw [hres, hq]

/-- **Multiplication by a power of `s` on a pure tensor.** Multiplying `t ⊗ q` by `s ^ m`
multiplies the tensor-power factor: the associator and the coherent multiplication of tensor
powers move `s ^ m` past the twist. -/
private theorem twistSectionByPower_tensorSectionAtOpen (s : L.sections) (n m : ℕ)
    (U : Opens X.toRingedSpace) (t : H.val.obj (op U))
    (q : (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L
      (n : ℤ)).val.obj (op U)) :
    twistSectionByPower X L H s n m U (tensorSectionAtOpen X L H U n t q) =
      tensorSectionAtOpen X L H U (n + m) t
        (((sectionRingMulIso X L n m).hom.val.app (op U)).hom
          (tensorSectionsAt (sectionSiteRing X) (sectionSiteSheaf X) (op U)
            (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ))
            (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (m : ℤ)) q
            ((TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L
              (m : ℤ)).val.map (terminal.from U).op (sectionPower X L s m)))) := by
  unfold twistSectionByPower twistedPowerAddIso
  simp only [tensorSectionAtOpen_eq_tensorSectionsAt, Iso.trans_hom, SheafOfModules.comp_val,
    PresheafOfModules.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [tensorSections_associatorAt, tensorSections_tensorProductIsoAt]
  rfl

/-- **Part (1) of Tag 01PW over a quasi-compact open, as a property of `(X, L, s, H)`.** Two
twisted sections of `H ⊗ L^{⊗ n}` over a quasi-compact open which agree on its intersection with
`X_s` agree after multiplication by every high enough power of `s`. -/
def HasTwistedCompactAnnihilation (s : L.sections) : Prop :=
  ∀ W : Opens X.toRingedSpace, IsCompact (W : Set X) → ∀ (n : ℕ)
    (a b : ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf X))⟩).obj (H)).obj ((TensorPower.tensorPower (sectionSiteRing X)
        (sectionSiteSheaf X)
        L (n : ℤ))))).val.obj (op W)),
    ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf X))⟩).obj (H)).obj ((TensorPower.tensorPower (sectionSiteRing X)
        (sectionSiteSheaf X)
          L (n : ℤ))))).val.map
        (homOfLE (inf_le_left : W ⊓ nonvanishingOpen L s ≤ W)).op a =
      ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
          Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
          ((sectionSiteSheaf X))⟩).obj (H)).obj ((TensorPower.tensorPower (sectionSiteRing X)
          (sectionSiteSheaf X)
          L (n : ℤ))))).val.map
        (homOfLE (inf_le_left : W ⊓ nonvanishingOpen L s ≤ W)).op b →
    ∃ k : ℕ, ∀ N : ℕ, k ≤ N →
      twistSectionByPower X L H s n N W a = twistSectionByPower X L H s n N W b

section ChartAnnihilation

attribute [local instance] moduleOfSections

/-- **A local equation for `s` in a frame cuts out the nonvanishing open.** If `g` trivializes
`L` over `U`, the restriction of `s` to `U` is `r • g` and the part of the nonvanishing open
inside `U` is exactly the basic open of `r`.

This sharpens `DCAG.SheafOfModules.exists_scalar_section_of_generator`, which gives only the
inclusion `X.basicOpen r ≤ X_s`; the converse inclusion is the other direction of the same germ
criterion `DCAG.SheafOfModules.mem_nonvanishingLocus_iff_isUnit_ringGerm`. -/
private lemma exists_scalar_section_inf_eq_basicOpen (s : L.sections)
    {U : Opens X.toRingedSpace} (g : GeneratorSections X.toRingedSpace L U) :
    ∃ r : (sectionSiteRing X).obj (op U),
      s.eval (op U) = r • g.val ∧ U ⊓ nonvanishingOpen L s = X.basicOpen r := by
  have hbij := g.property U le_rfl
  rw [generator_restrict_self L U g] at hbij
  obtain ⟨r, hr⟩ := hbij.surjective (s.eval (op U))
  refine ⟨r, hr.symm, le_antisymm (fun z hz => ?_) (fun z hz => ?_)⟩
  · exact (isUnit_ringGerm_iff_mem_basicOpen r z hz.1).mp
      ((mem_nonvanishingLocus_iff_isUnit_ringGerm L s g r hr.symm z hz.1).mp hz.2)
  · exact ⟨X.basicOpen_le r hz,
      (mem_nonvanishingLocus_iff_isUnit_ringGerm L s g r hr.symm z
        (X.basicOpen_le r hz)).mpr
        ((isUnit_ringGerm_iff_mem_basicOpen r z (X.basicOpen_le r hz)).mpr hz)⟩

/-- Two elements whose difference is annihilated by `r ^ e` have equal multiples by every higher
power of `r`. Stated at a bare module so that the exponent arithmetic is not performed against
the sheaf-theoretic types it is used at. -/
private theorem smul_pow_eq_of_pow_smul_sub_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (r : R) (u v : M) (e : ℕ) (h : r ^ e • (u - v) = 0) (N : ℕ) (hN : e ≤ N) :
    r ^ N • u = r ^ N • v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  have h1 : r ^ e • u = r ^ e • v := sub_eq_zero.mp ((smul_sub (r ^ e) u v).symm.trans h)
  rw [show r ^ (e + k) = r ^ k * r ^ e by rw [← pow_add, Nat.add_comm], mul_smul, mul_smul, h1]

/-- **The chart step of the comparison over a quasi-compact open.** Let `ℱ` be quasi-coherent and
let `a`, `b` be twisted sections of `ℱ ⊗ L^{⊗ n}` over an open `W` agreeing on `W ⊓ X_s`. Near
every point of `W` there is an open `V ≤ W` and an exponent `e` such that for `N ≥ e` the
multiplied sections `s^N · a` and `s^N · b` already agree on `V`.

The chart is an affine open inside a trivializing open for `L` and one for `L^{⊗ n}`; there the
frame turns `s` into `r · g` and identifies `V ⊓ X_s` with a basic open of `r`, so Tag 01I9 in the
module-valued form `DCAG.ModuleSectionExtension.exists_pow_smul_eq_zero` kills the difference
after one power of `r`, and the matching power of `s` is divisible by it. -/
private theorem exists_pow_twistSectionByPower_restrict_eq [F.IsQuasicoherent] (s : L.sections)
    (n : ℕ) (W : Opens X.toRingedSpace)
    (a b : ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf X))⟩).obj (F)).obj ((TensorPower.tensorPower (sectionSiteRing X)
        (sectionSiteSheaf X)
        L (n : ℤ))))).val.obj (op W))
    (hab : ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf X))⟩).obj (F)).obj ((TensorPower.tensorPower (sectionSiteRing X)
        (sectionSiteSheaf X)
            L (n : ℤ))))).val.map
          (homOfLE (inf_le_left : W ⊓ nonvanishingOpen L s ≤ W)).op a =
        ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
            Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
            ((sectionSiteSheaf X))⟩).obj (F)).obj ((TensorPower.tensorPower (sectionSiteRing X)
            (sectionSiteSheaf X)
            L (n : ℤ))))).val.map
          (homOfLE (inf_le_left : W ⊓ nonvanishingOpen L s ≤ W)).op b)
    (x : X) (hx : x ∈ W) :
    ∃ (V : Opens X.toRingedSpace) (hVW : V ≤ W) (e : ℕ), x ∈ V ∧ ∀ N : ℕ, e ≤ N →
      ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
          Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
          ((sectionSiteSheaf X))⟩).obj (F)).obj ((TensorPower.tensorPower (sectionSiteRing X)
          (sectionSiteSheaf X)
            L ((n + N : ℕ) : ℤ))))).val.map (homOfLE hVW).op
          (twistSectionByPower X L F s n N W a) =
        ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
            Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
            ((sectionSiteSheaf X))⟩).obj (F)).obj ((TensorPower.tensorPower (sectionSiteRing X)
            (sectionSiteSheaf X)
            L ((n + N : ℕ) : ℤ))))).val.map (homOfLE hVW).op
          (twistSectionByPower X L F s n N W b) := by
  obtain ⟨A, V', r, l, hxA, hAaff, hAW, hAV', hs, hr, ⟨eP⟩⟩ :=
    exists_isAffineOpen_localEquation_and_trivialization X L n s W hx
  have hle : X.basicOpen r ≤ W ⊓ nonvanishingOpen L s :=
    le_inf ((X.basicOpen_le r).trans hAW) hr
  -- restricting to the chart and then to the basic open of `r` is restricting through `W ⊓ X_s`
  have hzero := map_basicOpen_map_sub_eq_zero X _ hAW
    (inf_le_left : W ⊓ nonvanishingOpen L s ≤ W) r hle a b hab
  obtain ⟨e, he⟩ := exists_pow_smul_tensorSection_eq_zero (A := F)
    (P := TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ))
    hAaff hAV' eP r _ hzero
  refine ⟨A, hAW, e, hxA, fun N hN => ?_⟩
  have hsmul := smul_pow_eq_of_pow_smul_sub_eq_zero r _ _ e he N hN
  obtain ⟨q, hq⟩ := sectionPower_restrict_dvd_smul X L s A r l hs N
  rw [twistSectionByPower_res X L F s n N hAW a, twistSectionByPower_res X L F s n N hAW b]
  unfold twistSectionByPower
  rw [tensorSectionAtOpen_map_terminal_sectionPower X L _ s N r q hq,
    tensorSectionAtOpen_map_terminal_sectionPower X L _ s N r q hq, hsmul]

/-- **Part (1) of Tag 01PW over a quasi-compact open.** Let `X` be a scheme, `L` an invertible
`𝒪_X`-module, `s` a global section of `L` and `ℱ` a quasi-coherent `𝒪_X`-module. Two twisted
sections of `ℱ ⊗ L^{⊗ n}` over a quasi-compact open which agree on its intersection with `X_s`
agree after multiplication by every high enough power of `s`: this is
`DCAG.SheafOfModules.HasTwistedCompactAnnihilation`, so that property is not a hypothesis of
part (2) but a theorem. No hypothesis on `X` is needed beyond quasi-compactness of the open
itself, which the finite subcover consumes. -/
theorem hasTwistedCompactAnnihilation [F.IsQuasicoherent] (s : L.sections) :
    HasTwistedCompactAnnihilation X L F s := by
  classical
  intro W hW n a b hab
  choose VV hVV ee hmemV hresV using fun (x : X) (hx : x ∈ W) =>
    exists_pow_twistSectionByPower_restrict_eq X L F s n W a b hab x hx
  obtain ⟨σ, hσ⟩ := hW.elim_finite_subcover
    (fun i : {y : X // y ∈ W} => (VV i.1 i.2 : Set X))
    (fun i => (VV i.1 i.2).isOpen)
    (fun z hz => Set.mem_iUnion.2 ⟨⟨z, hz⟩, hmemV z hz⟩)
  obtain ⟨k, hk⟩ := Finite.exists_le fun i : {i : {y : X // y ∈ W} // i ∈ σ} => ee i.1.1 i.1.2
  refine ⟨k, fun N hN => ?_⟩
  refine sections_eq_of_open_cover X ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing
      X), Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
      ((sectionSiteSheaf X))⟩).obj (F)).obj ((TensorPower.tensorPower (sectionSiteRing X)
      (sectionSiteSheaf X)
      L ((n + N : ℕ) : ℤ))))) W
    (fun i : {i : {y : X // y ∈ W} // i ∈ σ} => VV i.1.1 i.1.2)
    (fun i => hVV i.1.1 i.1.2) (fun z hz => ?_) _ _ (fun i => ?_)
  · obtain ⟨i, hiσ, hzi⟩ : ∃ i ∈ σ, z ∈ VV i.1 i.2 := by simpa using hσ hz
    exact ⟨⟨i, hiσ⟩, hzi⟩
  · exact hresV i.1.1 i.1.2 N ((hk i).trans hN)

end ChartAnnihilation

end GradedSectionLocalization

end DCAG.SheafOfModules

end
