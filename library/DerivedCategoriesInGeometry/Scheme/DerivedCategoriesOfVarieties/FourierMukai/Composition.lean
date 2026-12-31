/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/FourierMukai/Composition.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import Preliminaries.Tags.StacksAttribute
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Intersection.TorFormula.CoherentTorSheaves
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.QuasiCoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Perfect.BaseChangeFour.FlatBaseChange
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormula
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalMonoidalStructure
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.SheavesOfModules.Duality.AffineProjectionFormula
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.MoreOnMorphisms.Perfect.TorIndependence

/-!
# Derived functors of morphisms of schemes

Short names for the derived pullback, the derived direct image and the derived tensor product on
schemes, with what the composition of Fourier-Mukai functors [Stacks, Tag 0FYS] needs of them:
quasi-coherent cohomology is preserved, derived pullback is monoidal, and there is a base change
map.

## Main definitions

* `AlgebraicGeometry.dpull`, `AlgebraicGeometry.dpush`, `AlgebraicGeometry.dtenR`: `L p^*`, `R p_*`
  and `- ⊗^𝐋 A`.
* `AlgebraicGeometry.IsQCohAll`: all cohomology sheaves are quasi-coherent.
* `AlgebraicGeometry.dbaseChange`: the base change map `R f_* ⋙ L g^* ⟶ L g'^* ⋙ R f'_*`.
* `AlgebraicGeometry.dpullTensorIso`: `L p^*(M ⊗^𝐋 A) ≅ L p^*M ⊗^𝐋 L p^*A`, naturally in `M`.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 08DW](https://stacks.math.columbia.edu/tag/08DW)
* [Stacks Project, Tag 08DX](https://stacks.math.columbia.edu/tag/08DX)
* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks Project, Tag 08HY](https://stacks.math.columbia.edu/tag/08HY)
* [Stacks Project, Tag 08IB](https://stacks.math.columbia.edu/tag/08IB)
* [Stacks Project, Tag 0FYS](https://stacks.math.columbia.edu/tag/0FYS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.DerivedTensor.RingedSite

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

/-! ### Short names for the three derived functors -/

section Notation

variable {V W : Scheme.{u}}

/-! ### The triple fibre product and the three projections it carries -/

section Geometry

variable {S X Y Z : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (h : Z ⟶ S)

/-- The triple fibre product `X ×_S Y ×_S Z`, left associated as `(X ×_S Y) ×_S Z`. -/
abbrev fourierMukaiTripleProduct : Scheme.{u} := pullback (pullback.snd f g ≫ g) h

/-- The projection `pr_{12} : X ×_S Y ×_S Z ⟶ X ×_S Y`. -/
abbrev fourierMukaiPr12 : fourierMukaiTripleProduct f g h ⟶ pullback f g :=
  pullback.fst (pullback.snd f g ≫ g) h

/-- The projection `pr_3 : X ×_S Y ×_S Z ⟶ Z`. -/
abbrev fourierMukaiPr3 : fourierMukaiTripleProduct f g h ⟶ Z :=
  pullback.snd (pullback.snd f g ≫ g) h

/-- The projection `pr_{23} : X ×_S Y ×_S Z ⟶ Y ×_S Z`. -/
def fourierMukaiPr23 : fourierMukaiTripleProduct f g h ⟶ pullback g h :=
  pullback.lift (fourierMukaiPr12 f g h ≫ pullback.snd f g) (fourierMukaiPr3 f g h)
    ((Category.assoc _ _ _).trans pullback.condition)

/-- The projection `pr_{13} : X ×_S Y ×_S Z ⟶ X ×_S Z`. -/
def fourierMukaiPr13 : fourierMukaiTripleProduct f g h ⟶ pullback f h :=
  pullback.lift (fourierMukaiPr12 f g h ≫ pullback.fst f g) (fourierMukaiPr3 f g h)
    (by
      have h₁ : pullback.fst f g ≫ f = pullback.snd f g ≫ g := pullback.condition
      have h₂ : fourierMukaiPr12 f g h ≫ (pullback.snd f g ≫ g) =
          fourierMukaiPr3 f g h ≫ h := pullback.condition
      rw [Category.assoc, h₁, h₂])

/-- `pr_{23}` followed by the projection to `Y` is `pr_{12}` followed by the projection
to `Y`. -/
@[simp] lemma fourierMukaiPr23_fst :
    fourierMukaiPr23 f g h ≫ pullback.fst g h = fourierMukaiPr12 f g h ≫ pullback.snd f g :=
  pullback.lift_fst _ _ _

/-- `pr_{23}` followed by the projection to `Z` is `pr_3`. -/
@[simp] lemma fourierMukaiPr23_snd :
    fourierMukaiPr23 f g h ≫ pullback.snd g h = fourierMukaiPr3 f g h :=
  pullback.lift_snd _ _ _

/-- `pr_{13}` followed by the projection to `X` is `pr_{12}` followed by the projection
to `X`. -/
@[simp] lemma fourierMukaiPr13_fst :
    fourierMukaiPr13 f g h ≫ pullback.fst f h = fourierMukaiPr12 f g h ≫ pullback.fst f g :=
  pullback.lift_fst _ _ _

/-- `pr_{13}` followed by the projection to `Z` is `pr_3`. -/
@[simp] lemma fourierMukaiPr13_snd :
    fourierMukaiPr13 f g h ≫ pullback.snd f h = fourierMukaiPr3 f g h :=
  pullback.lift_snd _ _ _

/-- **The triple fibre product is the fibre product of `X ×_S Y` and `Y ×_S Z` over `Y`**: the
square with sides `pr_{12}`, `pr_{23}` over the two projections to `Y` is cartesian. -/
lemma isPullback_fourierMukaiPr12_pr23 :
    IsPullback (fourierMukaiPr12 f g h) (fourierMukaiPr23 f g h) (pullback.snd f g)
      (pullback.fst g h) :=
  IsPullback.of_isLimit (pullbackPullbackLeftIsPullback f g g h)

/-- `pr_{12}` is quasi-compact when `h` is, being a base change of `h`. -/
instance quasiCompact_fourierMukaiPr12 [QuasiCompact h] :
    QuasiCompact (fourierMukaiPr12 f g h) :=
  inferInstanceAs (QuasiCompact (pullback.fst (pullback.snd f g ≫ g) h))

/-- `pr_{12}` is quasi-separated when `h` is, being a base change of `h`. -/
instance quasiSeparated_fourierMukaiPr12 [QuasiSeparated h] :
    QuasiSeparated (fourierMukaiPr12 f g h) :=
  inferInstanceAs (QuasiSeparated (pullback.fst (pullback.snd f g ≫ g) h))

/-- `pr_{23}` is quasi-compact: its composite with the quasi-separated structure morphism
`Y ×_S Z ⟶ S` is the quasi-compact structure morphism of the triple fibre product. -/
instance quasiCompact_fourierMukaiPr23 [QuasiCompact f] [QuasiCompact g] [QuasiCompact h]
    [QuasiSeparated g] [QuasiSeparated h] : QuasiCompact (fourierMukaiPr23 f g h) := by
  have : QuasiCompact (fourierMukaiPr23 f g h ≫ (pullback.snd g h ≫ h)) := by
    rw [← Category.assoc, fourierMukaiPr23_snd]; infer_instance
  exact QuasiCompact.of_comp (fourierMukaiPr23 f g h) (pullback.snd g h ≫ h)

/-- `pr_{23}` is quasi-separated: its composite with the structure morphism `Y ×_S Z ⟶ S` is
the quasi-separated structure morphism of the triple fibre product. -/
instance quasiSeparated_fourierMukaiPr23 [QuasiSeparated f] [QuasiSeparated g]
    [QuasiSeparated h] : QuasiSeparated (fourierMukaiPr23 f g h) := by
  have : QuasiSeparated (fourierMukaiPr23 f g h ≫ (pullback.snd g h ≫ h)) := by
    rw [← Category.assoc, fourierMukaiPr23_snd]; infer_instance
  exact QuasiSeparated.of_comp (fourierMukaiPr23 f g h) (pullback.snd g h ≫ h)

/-- `pr_{13}` is quasi-compact: its composite with the quasi-separated structure morphism
`X ×_S Z ⟶ S` is the quasi-compact structure morphism of the triple fibre product. -/
instance quasiCompact_fourierMukaiPr13 [QuasiCompact f] [QuasiCompact g] [QuasiCompact h]
    [QuasiSeparated f] [QuasiSeparated h] : QuasiCompact (fourierMukaiPr13 f g h) := by
  have : QuasiCompact (fourierMukaiPr13 f g h ≫ (pullback.snd f h ≫ h)) := by
    rw [← Category.assoc, fourierMukaiPr13_snd]; infer_instance
  exact QuasiCompact.of_comp (fourierMukaiPr13 f g h) (pullback.snd f h ≫ h)

/-- `pr_{13}` is quasi-separated: its composite with the structure morphism `X ×_S Z ⟶ S` is
the quasi-separated structure morphism of the triple fibre product. -/
instance quasiSeparated_fourierMukaiPr13 [QuasiSeparated f] [QuasiSeparated g]
    [QuasiSeparated h] : QuasiSeparated (fourierMukaiPr13 f g h) := by
  have : QuasiSeparated (fourierMukaiPr13 f g h ≫ (pullback.snd f h ≫ h)) := by
    rw [← Category.assoc, fourierMukaiPr13_snd]; infer_instance
  exact QuasiSeparated.of_comp (fourierMukaiPr13 f g h) (pullback.snd f h ≫ h)

end Geometry

/-! ### Tor independence of the two factors over the middle scheme -/

/-- Tor independence of two schemes over a base is unchanged when the second structure morphism
is precomposed with an isomorphism: the two sources have identified stalks, compatibly with the
algebra structures over the stalks of the base. -/
private lemma torIndependent_comp_iso_right {S X Y Y' : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (e : Y' ≅ Y) (hTor : TorIndependent f g) : TorIndependent f (e.hom ≫ g) := by
  intro x y hxy
  let R := S.presheaf.stalk (f.base x)
  let A := X.presheaf.stalk x
  let B := Y.presheaf.stalk (e.hom.base y)
  let B' := Y'.presheaf.stalk y
  let _ : Algebra R A := (f.stalkMap x).hom.toAlgebra
  let _ : Algebra R B :=
    (eqToHom (congrArg S.presheaf.stalk hxy) ≫ g.stalkMap (e.hom.base y)).hom.toAlgebra
  let _ : Algebra R B' :=
    (eqToHom (congrArg S.presheaf.stalk hxy) ≫ (e.hom ≫ g).stalkMap y).hom.toAlgebra
  let l : B →ₗ[R] B' :=
    { toFun := (e.hom.stalkMap y).hom
      map_add' := map_add _
      map_smul' := by
        intro r b
        change (e.hom.stalkMap y).hom
            (((eqToHom (congrArg S.presheaf.stalk hxy) ≫
              g.stalkMap (e.hom.base y)).hom r) * b) =
            ((eqToHom (congrArg S.presheaf.stalk hxy) ≫
              (e.hom ≫ g).stalkMap y).hom r) * (e.hom.stalkMap y).hom b
        rw [map_mul, Scheme.Hom.stalkMap_comp]
        rfl }
  let i := (LinearEquiv.ofBijective l
    (ConcreteCategory.bijective_of_isIso (e.hom.stalkMap y))).toModuleIso
  intro n hn
  exact (((Tor (ModuleCat R) n).obj (ModuleCat.of R A)).mapIso i).isZero_iff.mp
    (hTor x (e.hom.base y) hxy n hn)

/-- **The two factors of the triple fibre product are tor independent over the middle scheme.**
If `X` and `Z` are tor independent over `S` and `Y ⟶ S` is flat, then `X ×_S Y` and `Y ×_S Z`
are tor independent over `Y`.  This is [Stacks, Tag 0FXW] for the flat base change `Y ⟶ S`,
followed by the symmetry `Y ×_S Z ≅ Z ×_S Y`.

No `@[stacks 0FXW]` attribute is carried here: Tag 0FXW is
`AlgebraicGeometry.torIndependent_pullback_of_flat`, and this is an application of it at a
particular pair of projections, not a clause of its statement. -/
lemma torIndependent_fourierMukaiMiddle {S X Y Z : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (h : Z ⟶ S) [Flat g] (htor : TorIndependent f h) :
    TorIndependent (pullback.snd f g) (pullback.fst g h) := by
  have H := torIndependent_comp_iso_right (pullback.snd f g) (pullback.snd h g)
    (pullbackSymmetry g h) (torIndependent_pullback_of_flat f h g htor)
  simpa only [pullbackSymmetry_hom_comp_snd] using H

/-! ### The convolution kernel -/

section Convolution

variable {S X Y Z : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (h : Z ⟶ S)

/-- The complex `L pr_{12}^* K ⊗^𝐋 L pr_{23}^* K'` on the triple fibre product
`X ×_S Y ×_S Z`. -/
def fourierMukaiConvolutionTensor (K : DerivedCategory (pullback f g).Modules)
    (K' : DerivedCategory (pullback g h).Modules) :
    DerivedCategory (fourierMukaiTripleProduct f g h).Modules :=
  (((derivedTensorProductFunctor
        (fourierMukaiTripleProduct f g h).toRingedSpace.sheaf).flip.obj
      ((derivedPullback (fourierMukaiPr23 f g h).toLRSHom.toShHom).obj K')).obj
    ((derivedPullback (fourierMukaiPr12 f g h).toLRSHom.toShHom).obj K))

/-- **The convolution kernel** ([Stacks, Tag 0FYS]):
`K'' = R pr_{13,*}(L pr_{12}^* K ⊗^𝐋_{𝒪_{X ×_S Y ×_S Z}} L pr_{23}^* K')`, a complex on `X ×_S Z`.
-/
@[stacks 0FYS "the convolution kernel `K''`"]
def fourierMukaiConvolution (K : DerivedCategory (pullback f g).Modules)
    (K' : DerivedCategory (pullback g h).Modules) : DerivedCategory (pullback f h).Modules :=
  (derivedPushforward (fourierMukaiPr13 f g h).toLRSHom.toShHom).obj
    (fourierMukaiConvolutionTensor f g h K K')

end Convolution

/-- `L p^* : D(𝒪_W) ⥤ D(𝒪_V)`, the derived pullback along a morphism of schemes. An abbreviation, so
that the lemmas on ringed spaces apply. -/
abbrev dpull (p : V ⟶ W) : DerivedCategory W.Modules ⥤ DerivedCategory V.Modules :=
  derivedPullback p.toLRSHom.toShHom

/-- `R p_* : D(𝒪_V) ⥤ D(𝒪_W)`, the derived direct image along a morphism of schemes. An
abbreviation, so that the lemmas on ringed spaces apply. -/
abbrev dpush (p : V ⟶ W) : DerivedCategory V.Modules ⥤ DerivedCategory W.Modules :=
  derivedPushforward p.toLRSHom.toShHom

/-- `- ⊗^𝐋 A` on `D(𝒪_W)`. An abbreviation, so that the lemmas on ringed spaces apply. -/
abbrev dtenR (W : Scheme.{u}) (A : DerivedCategory W.Modules) :
    DerivedCategory W.Modules ⥤ DerivedCategory W.Modules :=
  (derivedTensorProductFunctor W.toRingedSpace.sheaf).flip.obj A

/-- All cohomology sheaves of a complex on a scheme are quasi-coherent. -/
abbrev IsQCohAll (A : DerivedCategory W.Modules) : Prop :=
  ∀ j : ℤ, ((DerivedCategory.homologyFunctor W.Modules j).obj A).IsQuasicoherent

/-- The morphism of ringed spaces of a composition of morphisms of schemes is the composition of
their morphisms of ringed spaces. -/
lemma shHom_comp {U : Scheme.{u}} (p : U ⟶ V) (q : V ⟶ W) :
    (p ≫ q).toLRSHom.toShHom = p.toLRSHom.toShHom ≫ q.toLRSHom.toShHom := by
  rw [Scheme.Hom.comp_toLRSHom, LocallyRingedSpace.comp_toShHom]

/-- A commutative square of schemes gives one of ringed spaces. -/
lemma shHom_comp_eq {U V V' W : Scheme.{u}} {p : U ⟶ V} {q : V ⟶ W} {p' : U ⟶ V'}
    {q' : V' ⟶ W} (hpq : p ≫ q = p' ≫ q') :
    p.toLRSHom.toShHom ≫ q.toLRSHom.toShHom =
      p'.toLRSHom.toShHom ≫ q'.toLRSHom.toShHom := by
  rw [← shHom_comp p q, ← shHom_comp p' q', hpq]

/-- **[Stacks, Tag 0D5S] for schemes**, at two factorizations of one morphism:
`L q^* ⋙ L p^* ≅ L q'^* ⋙ L p'^*` when `p ≫ q = p' ≫ q'`, both sides being the derived
pullback along that common composite. -/
public def dpullCompIsoEq {U V V' W : Scheme.{u}} (p : U ⟶ V) (q : V ⟶ W) (p' : U ⟶ V')
    (q' : V' ⟶ W) (hpq : p ≫ q = p' ≫ q') : dpull q ⋙ dpull p ≅ dpull q' ⋙ dpull p' := by
  refine DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical
      p.toLRSHom.toShHom q.toLRSHom.toShHom ≪≫ ?_ ≪≫
    (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical
      p'.toLRSHom.toShHom q'.toLRSHom.toShHom).symm
  exact eqToIso (by rw [shHom_comp_eq hpq])

/-- Derived pullback preserves quasi-coherent cohomology [Stacks, Tag 08DW]. -/
lemma isQCohAll_dpull (p : V ⟶ W) {A : DerivedCategory W.Modules} (hA : IsQCohAll A) :
    IsQCohAll ((dpull p).obj A) :=
  fun j ↦ DCAG.Duality.isQuasicoherent_homology_derivedPullback_anyModel p A hA j

/-- The derived tensor product preserves quasi-coherent cohomology [Stacks, Tag 08DX]. -/
lemma isQCohAll_dtenR {A B : DerivedCategory W.Modules} (hA : IsQCohAll A)
    (hB : IsQCohAll B) : IsQCohAll ((dtenR W B).obj A) :=
  fun j ↦ TorFormula.isQuasicoherent_homology_derivedTensor W A B hA hB j

/-- Quasi-coherence is preserved by derived direct image along a quasi-compact and
quasi-separated morphism, [Stacks, Tag 08D5] part (1). -/
private lemma isQCohAll_dpush (p : V ⟶ W) [QuasiCompact p] [QuasiSeparated p]
    {A : DerivedCategory V.Modules} (hA : IsQCohAll A) : IsQCohAll ((dpush p).obj A) :=
  fun j => isQuasicoherent_derivedPushforward p ⟨A, hA⟩ j

/-! ### Quasi-coherence of the convolution kernel -/

section ConvolutionQCoh

variable {S X Y Z : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (h : Z ⟶ S)

/-- The cohomology sheaves of `L pr_{12}^* K ⊗^𝐋 L pr_{23}^* K'` are quasi-coherent, because derived
pullback and derived tensor product preserve this property ([Stacks, Tag 08DW], [Stacks, Tag 08DX]).
-/
lemma isQCohAll_fourierMukaiConvolutionTensor
    {K : DerivedCategory (pullback f g).Modules} (hK : IsQCohAll K)
    {K' : DerivedCategory (pullback g h).Modules} (hK' : IsQCohAll K') :
    IsQCohAll (fourierMukaiConvolutionTensor f g h K K') :=
  isQCohAll_dtenR (isQCohAll_dpull _ hK) (isQCohAll_dpull _ hK')

variable [QuasiCompact f] [QuasiSeparated f] [QuasiCompact g] [QuasiSeparated g]
  [QuasiCompact h] [QuasiSeparated h]

/-- **The convolution kernel has quasi-coherent cohomology sheaves**, so the Fourier-Mukai functor
it defines carries `D_QCoh(𝒪_X)` into `D_QCoh(𝒪_Z)`
(`AlgebraicGeometry.isQuasicoherent_homology_fourierMukai`). Derived pullback, derived tensor
product and the derived direct image along the quasi-compact and quasi-separated morphism `pr_{13}`
preserve quasi-coherence of the cohomology sheaves. -/
@[stacks 0FYS "quasi-coherence of the convolution kernel; the clause making the statement \
  of the lemma meaningful"]
theorem isQuasicoherent_homology_fourierMukaiConvolution
    {K : DerivedCategory (pullback f g).Modules}
    (hK : ∀ j : ℤ, ((DerivedCategory.homologyFunctor (pullback f g).Modules j).obj
      K).IsQuasicoherent)
    {K' : DerivedCategory (pullback g h).Modules}
    (hK' : ∀ j : ℤ, ((DerivedCategory.homologyFunctor (pullback g h).Modules j).obj
      K').IsQuasicoherent)
    (j : ℤ) :
    ((DerivedCategory.homologyFunctor (pullback f h).Modules j).obj
      (fourierMukaiConvolution f g h K K')).IsQuasicoherent :=
  isQCohAll_dpush _ (isQCohAll_fourierMukaiConvolutionTensor f g h hK hK') j

end ConvolutionQCoh

end Notation

/-! ### Compatibilities, as natural transformations -/

section Comparisons

/-- An isomorphism `T(-, -) ⋙ P ≅ T'(P -, P -)` of bifunctors gives, for each `A`, an isomorphism of
functors `(- ⊗ A) ⋙ P ≅ P ⋙ (- ⊗ P A)`, where `⊗` stands for `T` and `T'`. -/
def flipWhiskerIso {C D : Type*} [Category C] [Category D]
    {T : C ⥤ C ⥤ C} {T' : D ⥤ D ⥤ D} {P : C ⥤ D}
    (e : Functor.uncurry.obj T ⋙ P ≅ P.prod P ⋙ Functor.uncurry.obj T') (A : C) :
    T.flip.obj A ⋙ P ≅ P ⋙ T'.flip.obj (P.obj A) := by
  refine NatIso.ofComponents (fun M ↦ e.app (M, A)) ?_
  intro M N a
  have hn := e.hom.naturality (X := (M, A)) (Y := (N, A)) (a, 𝟙 A)
  dsimp at hn ⊢
  simpa only [CategoryTheory.Functor.map_id, Category.comp_id] using hn

variable {V W : Scheme.{u}}

/-- Derived pullback is monoidal [Stacks, Tag 079U]: `(- ⊗^𝐋 A) ⋙ L p^* ≅ L p^* ⋙ (- ⊗^𝐋 L p^* A)`.
-/
def dpullTensorIso (p : V ⟶ W) (A : DerivedCategory W.Modules) :
    dtenR W A ⋙ dpull p ≅ dpull p ⋙ dtenR V ((dpull p).obj A) :=
  flipWhiskerIso (DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso
    p.toLRSHom.toShHom) A

/-- The base change map `R f_* ⋙ L g^* ⟶ L g'^* ⋙ R f'_*` of a commutative square of schemes
[Stacks, Tag 08HY]. An abbreviation, so that the lemmas on ringed spaces apply. -/
abbrev dbaseChange {X' X S' S : Scheme.{u}} (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S)
    (g : S' ⟶ S) (sq : g'.toLRSHom.toShHom ≫ f.toLRSHom.toShHom =
      f'.toLRSHom.toShHom ≫ g.toLRSHom.toShHom) :
    dpush f ⋙ dpull g ⟶ dpull g' ⋙ dpush f' :=
  DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeSquare g'.toLRSHom.toShHom
    f'.toLRSHom.toShHom f.toLRSHom.toShHom g.toLRSHom.toShHom sq

end Comparisons

end AlgebraicGeometry
