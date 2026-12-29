/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/Existence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.AffineQcohEquivalence.Basic
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import SchemeTheory.Descent.EtaleLocal.Fiber
public import SchemeTheory.Descent.Germs.EtaleFibreSupportDimension
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.BaseChangeAt
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.Join
public import SchemeTheory.MoreOnFlatness.Devissage.EtaleNeighborhoodComplete
public import SchemeTheory.MoreOnFlatness.Devissage.Glueing
public import SchemeTheory.MoreOnFlatness.Devissage.OneStep.FreeMap
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme

/-!
# Existence of a complete dévissage after elementary étale neighbourhoods

Stacks 05HR asserts that a finite-type quasi-coherent module `F` on a scheme `X` locally of
finite type over `S` acquires a complete dévissage at a chosen point `x` after passing to
elementary étale neighbourhoods of `x` and of its image `s`. The proof is an induction on the
dimension `d` of the support of `F` on the fibre of `X` through `x`.

Stacks 05HU is the version of this over a whole fibre, for `X` of finite type over `S`: a single
elementary étale neighbourhood `(S', s')` of `s` and finitely many étale morphisms
`hᵢ : Yᵢ ⟶ X ×_S S'` whose images cover the fibre `(X_{S'})_{s'} = X_s`, with a complete
dévissage of the pullback of `F` to each `Yᵢ` over `s'`. Quasi-compactness of the fibre reduces
it to Stacks 05HR at each of its points, and Stacks 05HJ carries the dévissages obtained there
to the common neighbourhood.

This module carries the induction. It is organised around the predicate
`AlgebraicGeometry.HasEtaleNeighborhoodCompleteDevissageAt`, which names the conclusion of
Stacks 05HR, so that the inductive hypothesis is a statement about the same predicate at a
smaller dimension.

The induction runs as follows. If `x` is not in the support of `F` there is nothing to do: the
complement of the support is an open neighbourhood of `x` on which `F` pulls back to zero, and
the empty dévissage serves. Otherwise Stacks 05H6 produces elementary étale neighbourhoods over
which the pullback of `F` has a *one-step* dévissage `D` at the new point, and the conclusion of
Stacks 05HR is local for elementary étale neighbourhoods, so the problem may be replaced by the
one for the pullback. Stacks 05HF then produces a map `α` from a finite free module on the
smooth scheme `Y` of `D` to the direct image of the module on its closed subscheme, which is an
isomorphism over the residue field of the generic point of the distinguished fibre of `Y`, and
whose cokernel has strictly smaller fibre-support dimension. The induction applies to that
cokernel on `Y` over the new base, at the distinguished point `y` of `D`. Stacks 05HE then
transports the one-step dévissage through the two elementary étale neighbourhoods the inductive
hypothesis returns, and Stacks 05HK carries the complete dévissage of the cokernel to the fibre
product of those two neighbourhoods, producing the situation (a)–(d) of the source's final
paragraph. That paragraph — the shrinking of the one-step dévissage and of the complete
dévissage until the two fit together — is
`AlgebraicGeometry.exists_etaleNeighborhood_completeDevissageAt_of_cokernelDevissage`.

Two facts make the induction legitimate. First, the fibre-support dimension does not grow when
passing to an elementary étale neighbourhood: this is
`AlgebraicGeometry.fiberSupportDim_le_of_etaleSquare`, proved here from the étale invariance of
the local Krull dimension (Stacks 04N4, in the form
`AlgebraicGeometry.topologicalKrullDimAt_preimage_eq_of_etale`) together with the
dimension-attainment clause of a one-step dévissage at a point. Second, the dimension lives in
`WithBot ℕ∞`, which is well-founded for `<`, so the induction is a well-founded recursion on
that value rather than on a natural number — the source's `d` is an integer only because it
tacitly assumes the support nonempty.

## Main definitions

* `AlgebraicGeometry.HasEtaleNeighborhoodCompleteDevissageAt`: the conclusion of Stacks 05HR
  for `F/X/S` at `x`.
* `AlgebraicGeometry.fiberSupportDim`: the dimension of the support of `F` on the fibre of `f`
  through `x`, the quantity the induction of Stacks 05HR runs on.

## Main results

* `AlgebraicGeometry.fiberSupportDim_eq`: the fibre-support dimension read off the fibre over
  any point the structure morphism carries the given point to.
* `AlgebraicGeometry.isQuasicoherent_isFiniteType_cokernel`: the cokernel of a map out of a free
  module into the direct image of the module of a one-step dévissage is quasi-coherent of finite
  type.
* `IsGenericPoint.map_eq_of_isOpenMap`: a continuous open map into an
  irreducible space carries generic point to generic point.
* `AlgebraicGeometry.topologicalKrullDimAt_fiberSupport_eq_of_etaleSquare` and
  `AlgebraicGeometry.fiberSupportDim_le_of_etaleSquare`: the fibre-support dimension does not
  grow along an elementary étale neighbourhood carrying a one-step dévissage at a point.
* `AlgebraicGeometry.hasEtaleNeighborhoodCompleteDevissageAt`: Stacks 05HR.

## Implementation notes

`AlgebraicGeometry.hasEtaleNeighborhoodCompleteDevissageAt` is the whole covering set of
Stacks 05HR, and likewise
`AlgebraicGeometry.exists_etaleNeighborhood_completeDevissage_cover` of Stacks 05HU.

The common elementary étale neighbourhood of Stacks 05HU is the fibre product over `S` of the
finitely many neighbourhoods Stacks 05HR returns, shrunk to an affine open neighbourhood of its
distinguished point. The shrinking is not in the source, which applies Stacks 05HJ to a fibre
product that need not be affine; it costs nothing, since the conclusion only asserts that *some*
elementary étale neighbourhood works. That the fibre product of elementary neighbourhoods is
again elementary is read off a section `Spec κ(s) ⟶ S'` over `S` through the distinguished
point, which an elementary neighbourhood has and which a fibre product of two inherits.

Coverage of the fibre is stated for the fibre of the base-changed morphism, the right-hand side
of the source's `X_s = (X_{S'})_{s'}`; the identification itself is the comparison morphism of
fibres attached to the cartesian square, which is an isomorphism because the neighbourhood is
elementary. The covering open sets are the images in `X_s` of the fibres of the neighbourhoods of
Stacks 05HR; each is open because the induced morphism of fibres is étale (Stacks 04NI), and
finitely many suffice because a finite-type morphism has quasi-compact fibres.

The last paragraph of the source's proof — the one the source itself leaves to the reader, "We
suggest the reader do this on their own using Lemmas 05HA and 05HM instead of reading the proof
that follows" — is
`AlgebraicGeometry.exists_etaleNeighborhood_completeDevissageAt_of_cokernelDevissage` in
`library/SchemeTheory/MoreOnFlatness/Devissage/Complete/Join.lean`. Its data are the
situation (a)–(d) that everything here produces: a one-step dévissage of `F/X/S` at `x`, a
generically invertible map `α` out of a free module on its smooth scheme `Y`, an open immersion
of `Y` into a scheme `X₁` over `S` carrying a module whose restriction to `Y` is the cokernel of
`α`, and a complete dévissage of that module.

## References

* [Stacks Project, Tag 05HR](https://stacks.math.columbia.edu/tag/05HR)
* [Stacks Project, Tag 05HU](https://stacks.math.columbia.edu/tag/05HU)
* [Stacks Project, Tag 05H6](https://stacks.math.columbia.edu/tag/05H6)
* [Stacks Project, Tag 05HE](https://stacks.math.columbia.edu/tag/05HE)
* [Stacks Project, Tag 05HF](https://stacks.math.columbia.edu/tag/05HF)
* [Stacks Project, Tag 05HJ](https://stacks.math.columbia.edu/tag/05HJ)
* [Stacks Project, Tag 05HK](https://stacks.math.columbia.edu/tag/05HK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

/-! ### Generic points under an open map -/

/-- A continuous open map into an irreducible space carries the generic point of its source to
the generic point of its target: the image of the source is a nonempty open, hence dense, so the
closure of the image of the generic point is everything. -/
lemma IsGenericPoint.map_eq_of_isOpenMap {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [T0Space β] [PreirreducibleSpace β] {a : α} {b : β} {j : α → β}
    (hc : Continuous j) (hj : IsOpenMap j) (ha : IsGenericPoint a Set.univ)
    (hb : IsGenericPoint b Set.univ) : j a = b := by
  have hdense : Dense (Set.range j) :=
    (by simpa only [Set.image_univ] using hj Set.univ isOpen_univ :
      IsOpen (Set.range j)).dense ⟨j a, a, rfl⟩
  refine IsGenericPoint.eq ?_ hb
  simpa only [Set.image_univ, hdense.closure_eq] using ha.image hc

namespace AlgebraicGeometry

/-! ### The conclusion of Stacks 05HR -/

/-- The conclusion of **Stacks Project, Tag 05HR** for `F/X/S` at `x`: there are elementary
étale neighbourhoods `U` of `x` and `V` of the image of `x`, and a morphism `U ⟶ V` making the
square of the two structure morphisms commute and matching the distinguished points, such that
the pullback of `F` to `U` has a complete dévissage along `U ⟶ V` at the distinguished point. -/
def HasEtaleNeighborhoodCompleteDevissageAt {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] (x : X) :
    Prop :=
  ∃ (U : EtaleNeighborhood X x) (V : EtaleNeighborhood S (f x)) (h : U.scheme ⟶ V.scheme),
    U.IsElementary ∧ V.IsElementary ∧ (U.toBase ≫ f = h ≫ V.toBase) ∧ (h U.point = V.point) ∧
      ∃ (hft : LocallyOfFiniteType h)
        (hq : ((Scheme.Modules.pullback U.toBase).obj F).IsQuasicoherent)
        (hf : ((Scheme.Modules.pullback U.toBase).obj F).IsFiniteType),
        letI : LocallyOfFiniteType h := hft
        letI : ((Scheme.Modules.pullback U.toBase).obj F).IsQuasicoherent := hq
        letI : ((Scheme.Modules.pullback U.toBase).obj F).IsFiniteType := hf
        Nonempty (CompleteDevissageAt h ((Scheme.Modules.pullback U.toBase).obj F) U.point)

/-! ### The dimension the induction runs on -/

/-- The dimension of the support of `F` on the fibre of `f` through `x`. This is the quantity
`d = dim_x(Supp(F_s))` of the source's proof of Stacks 05HR, except that the dimension is taken
globally on the fibre rather than locally at `x`; the two agree as soon as a one-step dévissage
at `x` exists, which is what `AlgebraicGeometry.OneStepDevissageAt.dimension` records. -/
def fiberSupportDim {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (x : X) : WithBot ℕ∞ :=
  topologicalKrullDim (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))

/-- The fibre-support dimension may be read off the fibre over any point the structure
morphism carries `x` to. -/
lemma fiberSupportDim_eq {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (x : X) {t : S}
    (h : f x = t) :
    fiberSupportDim f F x =
      topologicalKrullDim (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι t)).obj F)) := by
  cases h
  rfl

/- `mem_supp_fiber_iff_mem_supp` stood here; it is now public in
`library/SchemeTheory/MoreOnFlatness/Devissage/EtaleNeighborhoodOneStep.lean`, which this
module imports, because the converse half of Tag 05H6 proved there needs it too. -/

/-- The comparison morphism of fibres attached to a commutative square is compatible with the
embeddings of the fibres into the sources. -/
private lemma fiberMap_comp_fiberι {U' U V' V : Scheme.{u}} (f' : U' ⟶ V') (g' : U' ⟶ U)
    (g : V' ⟶ V) (f : U ⟶ V) (hsq : g' ≫ f = f' ≫ g) (v' : V') :
    fiberMap f' g' g f hsq v' ≫ f.fiberι (g v') = f'.fiberι v' ≫ g' :=
  pullback.lift_fst _ _ _

/-- The comparison morphism of fibres, transported along an equality of the target point, is
compatible with the embeddings of the fibres into the sources. -/
private lemma fiberMap_fiberCongr_comp_fiberι {U' U V' V : Scheme.{u}} (f' : U' ⟶ V')
    (g' : U' ⟶ U) (g : V' ⟶ V) (f : U ⟶ V) (hsq : g' ≫ f = f' ≫ g) (v' : V') {s : V}
    (hs : g v' = s) :
    (fiberMap f' g' g f hsq v' ≫ (fiberCongr f hs).hom) ≫ f.fiberι s = f'.fiberι v' ≫ g' := by
  rw [Category.assoc, fiberCongr_hom_fiberι, fiberMap_comp_fiberι]

/-- The comparison morphism of fibres, transported along an equality of the target point, is
étale in a square with étale vertical arrows. -/
private lemma etale_fiberMap_fiberCongr {U' U V' V : Scheme.{u}} (f' : U' ⟶ V') (g' : U' ⟶ U)
    (g : V' ⟶ V) (f : U ⟶ V) (hsq : g' ≫ f = f' ≫ g) (v' : V') {s : V} (hs : g v' = s)
    [Etale g'] [Etale g] : Etale (fiberMap f' g' g f hsq v' ≫ (fiberCongr f hs).hom) := by
  have := etale_fiberMap f' g' g f hsq v'
  infer_instance

/-- The local dimension of the support on the distinguished fibre is unchanged by passage to a
pair of compatible étale neighbourhoods of `x` and of its image: the comparison morphism of the
two fibres is étale, and identifies one support with the inverse image of the other, so Stacks
04N4 applies. -/
lemma topologicalKrullDimAt_fiberSupport_eq_of_etaleSquare {X S : Scheme.{u}} (f : X ⟶ S)
    (F : X.Modules) [F.IsFiniteType] (x : X) (U : EtaleNeighborhood X x)
    (V : EtaleNeighborhood S (f x)) (k : U.scheme ⟶ V.scheme)
    (hsq : U.toBase ≫ f = k ≫ V.toBase)
    (hmem : U.point ∈ SheafOfModules.supp ((Scheme.Modules.pullback U.toBase).obj F)) :
    ∃ (hx : f.asFiber x ∈
        SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))
      (hu : k.asFiber U.point ∈ SheafOfModules.supp ((Scheme.Modules.pullback
        (k.fiberι (k U.point))).obj ((Scheme.Modules.pullback U.toBase).obj F))),
      topologicalKrullDimAt (SheafOfModules.supp ((Scheme.Modules.pullback
            (k.fiberι (k U.point))).obj ((Scheme.Modules.pullback U.toBase).obj F)))
          ⟨k.asFiber U.point, hu⟩ =
        topologicalKrullDimAt
          (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))
          ⟨f.asFiber x, hx⟩ := by
  classical
  have hxF : x ∈ SheafOfModules.supp F := by
    rw [DCAG.Modules.supp_pullback] at hmem
    simpa only [Set.mem_preimage, U.map_point] using hmem
  have hFT : ((Scheme.Modules.pullback U.toBase).obj F).IsFiniteType :=
    SheafOfModules.pullback_isFiniteType U.toBase.toLRSHom.toShHom F
  let := hFT
  set q := k U.point with hqdef
  have hbase : V.toBase q = f x := by
    have hsq' : f (U.toBase U.point) = V.toBase (k U.point) := by
      simpa only [← Scheme.Hom.comp_apply] using
        congrArg (fun m : U.scheme ⟶ S => m U.point) hsq
    exact hsq'.symm.trans (congrArg f U.map_point)
  set φ := fiberMap k U.toBase V.toBase f hsq q ≫ (fiberCongr f hbase).hom with hφ
  have : Etale φ := etale_fiberMap_fiberCongr k U.toBase V.toBase f hsq q hbase
  have hφcomp : φ ≫ f.fiberι (f x) = k.fiberι q ≫ U.toBase :=
    fiberMap_fiberCongr_comp_fiberι k U.toBase V.toBase f hsq q hbase
  set A : Set (f.fiber (f x)) :=
    SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F) with hA
  set B : Set (k.fiber q) :=
    SheafOfModules.supp ((Scheme.Modules.pullback (k.fiberι q)).obj
      ((Scheme.Modules.pullback U.toBase).obj F)) with hB
  have : ((Scheme.Modules.pullback (f.fiberι (f x))).obj F).IsFiniteType :=
    SheafOfModules.pullback_isFiniteType (f.fiberι (f x)).toLRSHom.toShHom F
  have hAclosed : IsClosed A := SheafOfModules.isClosed_supp _
  have hmap : ∀ z, f.fiberι (f x) (φ z) = U.toBase (k.fiberι q z) := fun z => by
    simpa only [Scheme.Hom.comp_apply] using congrArg (fun m : k.fiber q ⟶ X => m z) hφcomp
  have hAB : B = (φ : k.fiber q → f.fiber (f x)) ⁻¹' A := by
    rw [hA, hB, DCAG.Modules.supp_pullback, DCAG.Modules.supp_pullback,
      DCAG.Modules.supp_pullback]
    ext z
    simp only [Set.mem_preimage]
    rw [hmap]
  have hφpoint : φ (k.asFiber U.point) = f.asFiber x := by
    apply (f.fiberι (f x)).isEmbedding.injective
    rw [hmap, Scheme.Hom.fiberι_asFiber, U.map_point]
    simp
  have hx : f.asFiber x ∈ A := by
    rw [hA]
    exact (mem_supp_fiber_iff_mem_supp f F x).2 hxF
  have hu : k.asFiber U.point ∈ B := by
    rw [hB]
    exact (mem_supp_fiber_iff_mem_supp k ((Scheme.Modules.pullback U.toBase).obj F)
      U.point).2 hmem
  refine ⟨hx, hu, ?_⟩
  have hpPre : k.asFiber U.point ∈ (φ : k.fiber q → f.fiber (f x)) ⁻¹' A := by
    rwa [← hAB]
  have hpA : φ (k.asFiber U.point) ∈ A := hpPre
  calc
    topologicalKrullDimAt B ⟨k.asFiber U.point, hu⟩ =
        topologicalKrullDimAt ((φ : k.fiber q → f.fiber (f x)) ⁻¹' A)
          (Homeomorph.setCongr hAB ⟨k.asFiber U.point, hu⟩) :=
      topologicalKrullDimAt_eq_of_homeomorph (Homeomorph.setCongr hAB) _
    _ = topologicalKrullDimAt ((φ : k.fiber q → f.fiber (f x)) ⁻¹' A)
          ⟨k.asFiber U.point, hpPre⟩ := rfl
    _ = topologicalKrullDimAt A ⟨φ (k.asFiber U.point), hpA⟩ :=
      topologicalKrullDimAt_preimage_eq_of_etale φ A hAclosed ⟨k.asFiber U.point, hpPre⟩
    _ = topologicalKrullDimAt A ⟨f.asFiber x, hx⟩ :=
      congrArg (topologicalKrullDimAt A)
        (Subtype.ext hφpoint : (⟨φ (k.asFiber U.point), hpA⟩ : A) = _)

/-- **The fibre-support dimension does not grow along an elementary étale neighbourhood.** If
the pullback of `F` to an étale neighbourhood `U` of `x`, over an étale neighbourhood of the
image of `x`, has a one-step dévissage at the distinguished point of `U`, then its
fibre-support dimension there is at most that of `F` at `x`.

The one-step dévissage is what makes this true: it records that the dimension of the support on
the new distinguished fibre is attained at the new point, and the local dimension is an étale
invariant, so the new dimension equals the *local* dimension of the old support at `x`, which is
at most the old dimension. -/
lemma fiberSupportDim_le_of_etaleSquare {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] (x : X) (U : EtaleNeighborhood X x)
    (V : EtaleNeighborhood S (f x)) (k : U.scheme ⟶ V.scheme)
    (hsq : U.toBase ≫ f = k ≫ V.toBase) (hk : LocallyOfFiniteType k)
    (hq : ((Scheme.Modules.pullback U.toBase).obj F).IsQuasicoherent)
    (hf : ((Scheme.Modules.pullback U.toBase).obj F).IsFiniteType)
    (D : letI := hk; letI := hq; letI := hf
      OneStepDevissageAt k ((Scheme.Modules.pullback U.toBase).obj F) U.point) :
    fiberSupportDim k ((Scheme.Modules.pullback U.toBase).obj F) U.point ≤
      fiberSupportDim f F x := by
  let : LocallyOfFiniteType k := hk
  let : ((Scheme.Modules.pullback U.toBase).obj F).IsQuasicoherent := hq
  let : ((Scheme.Modules.pullback U.toBase).obj F).IsFiniteType := hf
  have hmem : U.point ∈ SheafOfModules.supp ((Scheme.Modules.pullback U.toBase).obj F) :=
    (mem_supp_fiber_iff_mem_supp k ((Scheme.Modules.pullback U.toBase).obj F) U.point).1
      D.mem_fiber_support
  obtain ⟨hx, hu, heq⟩ :=
    topologicalKrullDimAt_fiberSupport_eq_of_etaleSquare f F x U V k hsq hmem
  exact le_trans (le_of_eq (D.dimension.symm.trans heq))
    (topologicalKrullDimAt_le_topologicalKrullDim _)

/-! ### The cokernel of the free-module map -/

/-- The cokernel of a map from a free module into the direct image of the module of a one-step
dévissage is quasi-coherent and of finite type: all four schemes of a one-step dévissage are
affine and its finite morphism is affine, so the direct image is quasi-coherent of finite type,
the free module is quasi-coherent, and the cokernel of a map of quasi-coherent modules is
quasi-coherent, of finite type because it is a quotient of one. -/
lemma isQuasicoherent_isFiniteType_cokernel {X S : Scheme.{u}} {f : X ⟶ S}
    [LocallyOfFiniteType f] {F : X.Modules} [F.IsQuasicoherent] [F.IsFiniteType] {s : S}
    (E : OneStepDevissage f F s) {r : ℕ}
    (α : SheafOfModules.free (R := E.Y.ringCatSheaf) (ULift.{u} (Fin r)) ⟶
      (Scheme.Modules.pushforward E.π).obj E.G) :
    (cokernel α).IsQuasicoherent ∧ (cokernel α).IsFiniteType := by
  have : IsAffine E.Y := E.affine_Y
  have : IsAffine E.Z := E.affine_Z
  have : E.G.IsQuasicoherent := E.quasi_coherent_G
  have : E.G.IsFiniteType := E.finite_type_G
  have : IsFinite E.π := E.finite
  have : IsAffineHom E.π := E.finite.toIsAffineHom
  have hpushq : ((Scheme.Modules.pushforward E.π).obj E.G).IsQuasicoherent :=
    DCAG.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom E.π E.G
  have hpusht : ((Scheme.Modules.pushforward E.π).obj E.G).IsFiniteType :=
    DCAG.AlgebraicGeometry.PushforwardCoherent.isFiniteType_pushforward_of_isAffine E.π
      E.π.finite_appTop E.G
  have hfreeq :
      (SheafOfModules.free (R := E.Y.ringCatSheaf) (ULift.{u} (Fin r))).IsQuasicoherent :=
    DCAG.AlgebraicGeometry.AffineQcohEquivalence.isQuasicoherent_free (X := E.Y) _
  have := hpushq
  have := hpusht
  have := hfreeq
  have hepi : Epi (cokernel.π α) := coequalizer.π_epi
  refine ⟨DCAG.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_cokernel α, ?_⟩
  exact @DCAG.SheafOfModules.isFiniteType_of_epi'.{u} _ _ _ _ _ _ _ _ _ (cokernel.π α)
    inferInstance hepi

/-! ### The transported stage -/

/-- The inverse image of a quasi-coherent module of finite type is quasi-coherent and of finite
type. -/
private lemma isQuasicoherent_isFiniteType_pullback {X Y : Scheme.{u}} (g : X ⟶ Y) (M : Y.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] :
    ((Scheme.Modules.pullback g).obj M).IsQuasicoherent ∧
      ((Scheme.Modules.pullback g).obj M).IsFiniteType :=
  ⟨DCAG.Modules.isQuasicoherent_pullback g M ‹_›,
    SheafOfModules.pullback_isFiniteType g.toLRSHom.toShHom M⟩

/-- The source's proof of Stacks 05HR from the point at which Stacks 05HE has been applied: the
base change of the free-module map along the transported one-step dévissage is again invertible
over the generic point of the new distinguished fibre, its cokernel is the inverse image of the
old cokernel, and Stacks 05HK carries the complete dévissage of that cokernel to the fibre
product `X₁` of the two neighbourhoods. That is the situation (a)–(d) that
`AlgebraicGeometry.exists_etaleNeighborhood_completeDevissageAt_of_cokernelDevissage` consumes.

The invertibility over the generic point is the one new ingredient: the comparison morphism of
the two distinguished fibres is étale, hence open, and both fibres are irreducible, so it
carries the generic point of the new fibre to the generic point of the old one
(`IsGenericPoint.map_eq_of_isOpenMap`), which is exactly the hypothesis of
`AlgebraicGeometry.isIso_baseChangedAlpha_of_map_eq`. -/
private theorem glue_of_transportedDevissage
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (F : X.Modules)
    [F.IsQuasicoherent] [F.IsFiniteType] (x : X) (D : OneStepDevissageAt f F x) (r : ℕ)
    (α : SheafOfModules.free (R := D.toOneStepDevissage.Y.ringCatSheaf) (ULift.{u} (Fin r)) ⟶
      (Scheme.Modules.pushforward D.toOneStepDevissage.π).obj D.toOneStepDevissage.G)
    (hα : IsIso ((Scheme.Modules.pullback (D.toOneStepDevissage.Y.fromSpecResidueField
      (D.toOneStepDevissage.g.fiberι (f x)
        D.toOneStepDevissage.fiberGenericPoint))).map α))
    (C : D.toOneStepDevissage.Y.Modules) (eC : C ≅ cokernel α)
    (U₁ : EtaleNeighborhood D.toOneStepDevissage.Y D.y) (V₀ : EtaleNeighborhood S (f x))
    (h₁ : U₁.scheme ⟶ V₀.scheme)
    (hsq₁ : U₁.toBase ≫ D.toOneStepDevissage.g = h₁ ≫ V₀.toBase)
    (hpt₁ : h₁ U₁.point = V₀.point)
    (W : EtaleNeighborhood V₀.scheme V₀.point) (hW : W.IsElementary)
    (A : EtaleNeighborhood X x) (b : A.scheme ⟶ W.scheme) (hbpt : b A.point = W.point)
    (hl : LocallyOfFiniteType b)
    (hqA : ((Scheme.Modules.pullback A.toBase).obj F).IsQuasicoherent)
    (htA : ((Scheme.Modules.pullback A.toBase).obj F).IsFiniteType)
    (hl₁ : LocallyOfFiniteType h₁)
    (hq₁ : ((Scheme.Modules.pullback U₁.toBase).obj C).IsQuasicoherent)
    (hf₁ : ((Scheme.Modules.pullback U₁.toBase).obj C).IsFiniteType)
    (D'' : @OneStepDevissageAt A.scheme W.scheme b ((Scheme.Modules.pullback A.toBase).obj F)
      A.point hl hqA htA)
    {p : D''.toOneStepDevissage.Z ⟶ D.toOneStepDevissage.Z}
    (j : D''.toOneStepDevissage.Y ⟶ pullback h₁ W.toBase) (hj : IsOpenImmersion j)
    (hjg : D''.toOneStepDevissage.g = j ≫ pullback.snd h₁ W.toBase)
    (hjy : (j ≫ pullback.fst h₁ W.toBase) D''.y = U₁.point)
    (hz : IsPullback p D''.toOneStepDevissage.π D.toOneStepDevissage.π
      (j ≫ pullback.fst h₁ W.toBase ≫ U₁.toBase))
    (hG : D''.toOneStepDevissage.G = (Scheme.Modules.pullback p).obj D.toOneStepDevissage.G)
    (hC : Nonempty (@CompleteDevissageAt U₁.scheme V₀.scheme h₁
      ((Scheme.Modules.pullback U₁.toBase).obj C) U₁.point hl₁ hq₁ hf₁)) :
    @HasEtaleNeighborhoodCompleteDevissageAt A.scheme W.scheme b hl
      ((Scheme.Modules.pullback A.toBase).obj F) hqA htA A.point := by
  classical
  let : IsOpenImmersion j := hj
  let : LocallyOfFiniteType b := hl
  let : ((Scheme.Modules.pullback A.toBase).obj F).IsQuasicoherent := hqA
  let : ((Scheme.Modules.pullback A.toBase).obj F).IsFiniteType := htA
  let : LocallyOfFiniteType h₁ := hl₁
  let : ((Scheme.Modules.pullback U₁.toBase).obj C).IsQuasicoherent := hq₁
  let : ((Scheme.Modules.pullback U₁.toBase).obj C).IsFiniteType := hf₁
  have hXpb : IsPullback (pullback.fst h₁ W.toBase) (pullback.snd h₁ W.toBase) h₁ W.toBase :=
    IsPullback.of_hasPullback h₁ W.toBase
  have hl₂ : LocallyOfFiniteType (pullback.snd h₁ W.toBase) :=
    MorphismProperty.of_isPullback hXpb (P := @LocallyOfFiniteType) inferInstance
  let : LocallyOfFiniteType (pullback.snd h₁ W.toBase) := hl₂
  obtain ⟨hq₂, ht₂⟩ :=
    isQuasicoherent_isFiniteType_pullback (pullback.fst h₁ W.toBase)
      ((Scheme.Modules.pullback U₁.toBase).obj C)
  let := hq₂
  let := ht₂
  -- the stage the one-step dévissage and `α` define, and the base change of its free-module map.
  let stage : DevissageStage f F (f x) := DevissageStage.ofOneStepDevissageAt D r α hα
  let α'' := baseChangedAlpha stage D''.toOneStepDevissage hz hG
  have hβpt : (W.toBase ≫ V₀.toBase) (b A.point) = f x := by
    change V₀.toBase (W.toBase (b A.point)) = f x
    rw [hbpt, W.map_point, V₀.map_point]
  have hcomm' : (j ≫ pullback.fst h₁ W.toBase ≫ U₁.toBase) ≫ D.toOneStepDevissage.g =
      D''.toOneStepDevissage.g ≫ W.toBase ≫ V₀.toBase := by
    rw [hjg]
    simp only [Category.assoc, hsq₁, reassoc_of% hXpb.w]
  let ψ := fiberMap D''.toOneStepDevissage.g (j ≫ pullback.fst h₁ W.toBase ≫ U₁.toBase)
      (W.toBase ≫ V₀.toBase) D.toOneStepDevissage.g hcomm' (b A.point) ≫
    (fiberCongr D.toOneStepDevissage.g hβpt).hom
  have hψ : Etale ψ := etale_fiberMap_fiberCongr _ _ _ _ hcomm' _ hβpt
  have hgi₂ : GeometricallyIrreducible D''.toOneStepDevissage.g :=
    D''.toOneStepDevissage.geometrically_irreducible
  have hgi₁ : GeometricallyIrreducible D.toOneStepDevissage.g :=
    D.toOneStepDevissage.geometrically_irreducible
  have hηmap : ψ D''.toOneStepDevissage.fiberGenericPoint =
      D.toOneStepDevissage.fiberGenericPoint :=
    IsGenericPoint.map_eq_of_isOpenMap ψ.continuous ψ.isOpenMap
      D''.toOneStepDevissage.isGenericPoint_fiberGenericPoint
      D.toOneStepDevissage.isGenericPoint_fiberGenericPoint
  have hψcomp : ψ ≫ D.toOneStepDevissage.g.fiberι (f x) =
      D''.toOneStepDevissage.g.fiberι (b A.point) ≫
        (j ≫ pullback.fst h₁ W.toBase ≫ U₁.toBase) :=
    fiberMap_fiberCongr_comp_fiberι _ _ _ _ hcomm' _ hβpt
  have hη : (j ≫ pullback.fst h₁ W.toBase ≫ U₁.toBase)
        (D''.toOneStepDevissage.g.fiberι (b A.point)
          D''.toOneStepDevissage.fiberGenericPoint) =
      D.toOneStepDevissage.g.fiberι (f x) D.toOneStepDevissage.fiberGenericPoint := by
    rw [← hηmap]
    exact (congrArg (fun m : D''.toOneStepDevissage.g.fiber (b A.point) ⟶
      D.toOneStepDevissage.Y => m D''.toOneStepDevissage.fiberGenericPoint) hψcomp).symm
  have hα'' : IsIso ((Scheme.Modules.pullback (D''.toOneStepDevissage.Y.fromSpecResidueField
      (D''.toOneStepDevissage.g.fiberι (b A.point)
        D''.toOneStepDevissage.fiberGenericPoint))).map α'') :=
    isIso_baseChangedAlpha_of_map_eq stage D''.toOneStepDevissage hz hG hη
  -- the cokernel of the base-changed map is the inverse image of the old cokernel.
  have ecok : (Scheme.Modules.pullback (j ≫ pullback.fst h₁ W.toBase ≫ U₁.toBase)).obj
      (cokernel α) ≅ cokernel α'' :=
    cokernelIsoOfAlphaComparison (D := stage)
      (D' := DevissageStage.ofOneStepDevissageAt D'' r α'' hα'') hz hG rfl
      (baseChangedAlpha_comp stage D''.toOneStepDevissage hz hG)
  have eF₁ : (Scheme.Modules.pullback j).obj
      ((Scheme.Modules.pullback (pullback.fst h₁ W.toBase)).obj
        ((Scheme.Modules.pullback U₁.toBase).obj C)) ≅ cokernel α'' := by
    refine Iso.trans ?_ ecok
    refine Iso.trans ((Scheme.Modules.pullback j).mapIso
      ((Scheme.Modules.pullbackComp (pullback.fst h₁ W.toBase) U₁.toBase).app C)) ?_
    refine Iso.trans ((Scheme.Modules.pullbackComp j
      (pullback.fst h₁ W.toBase ≫ U₁.toBase)).app C) ?_
    exact (Scheme.Modules.pullback (j ≫ pullback.fst h₁ W.toBase ≫ U₁.toBase)).mapIso eC
  -- Stacks 05HK: base-change the complete dévissage of the cokernel to the fibre product.
  have hjy' : pullback.fst h₁ W.toBase (j D''.y) = U₁.point := by simpa using hjy
  have hf₁pt : pullback.snd h₁ W.toBase (j D''.y) = W.point := by
    have h4 := congrArg (fun m : D''.toOneStepDevissage.Y ⟶ W.scheme => m D''.y) hjg
    simp only [Scheme.Hom.comp_apply] at h4
    rw [← h4]
    exact D''.g_y.trans hbpt
  have hWaff : IsAffine W.scheme := D''.toOneStepDevissage.affine_S
  let : IsAffine W.scheme := hWaff
  have hs : W.toBase (pullback.snd h₁ W.toBase (j D''.y)) = h₁ U₁.point := by
    rw [hf₁pt, W.map_point, hpt₁]
  have hres : IsIso (W.toBase.residueFieldMap (pullback.snd h₁ W.toBase (j D''.y))) := by
    rw [Scheme.Hom.isIso_residueFieldMap_congr W.toBase hf₁pt]
    exact (EtaleNeighborhood.isElementary_iff W).mp hW
  have hCD : Nonempty (CompleteDevissageAt (pullback.snd h₁ W.toBase)
      ((Scheme.Modules.pullback (pullback.fst h₁ W.toBase)).obj
        ((Scheme.Modules.pullback U₁.toBase).obj C)) (j D''.y)) := by
    obtain ⟨CD⟩ := hC
    cases CD with
    | empty hzero =>
      exact ⟨CompleteDevissageAt.empty
        ((Scheme.Modules.pullback (pullback.fst h₁ W.toBase)).map_isZero hzero)⟩
    | nonempty data =>
      obtain ⟨data', hbc⟩ := exists_completeDevissage_baseChange
        (s' := pullback.snd h₁ W.toBase (j D''.y)) hs data.toNonemptyCompleteDevissage
        (pullback.fst h₁ W.toBase) hXpb (Iso.refl _)
      obtain ⟨DAt', -, -⟩ := exists_completeDevissageAt_baseChange (x' := j D''.y) hs hres data
        (pullback.fst h₁ W.toBase) hXpb (Iso.refl _) hjy' data' hbc
      exact ⟨CompleteDevissageAt.nonempty DAt'⟩
  exact exists_etaleNeighborhood_completeDevissageAt_of_cokernelDevissage b
    ((Scheme.Modules.pullback A.toBase).obj F) A.point D'' r α'' hα''
    (pullback.snd h₁ W.toBase) _ hl₂ hq₂ ht₂ j hj hjg.symm ⟨eF₁⟩ hCD

/-! ### The induction step, given a one-step dévissage -/

/-- The induction step of Stacks 05HR once Stacks 05H6 and Stacks 05HF have done their work:
given a one-step dévissage of `F/X/S` at `x`, a generically invertible map `α` out of a free
module, and the conclusion of Stacks 05HR for the cokernel of `α` on the smooth scheme, Stacks
05HE transports the one-step dévissage through the two neighbourhoods the latter provides, and
`AlgebraicGeometry.glue_of_transportedDevissage` finishes. -/
private theorem glue_of_oneStepDevissage
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (F : X.Modules)
    [F.IsQuasicoherent] [F.IsFiniteType] (x : X) (D : OneStepDevissageAt f F x) (r : ℕ)
    (α : SheafOfModules.free (R := D.toOneStepDevissage.Y.ringCatSheaf) (ULift.{u} (Fin r)) ⟶
      (Scheme.Modules.pushforward D.toOneStepDevissage.π).obj D.toOneStepDevissage.G)
    (hα : IsIso ((Scheme.Modules.pullback (D.toOneStepDevissage.Y.fromSpecResidueField
      (D.toOneStepDevissage.g.fiberι (f x)
        D.toOneStepDevissage.fiberGenericPoint))).map α))
    (C : D.toOneStepDevissage.Y.Modules) (eC : C ≅ cokernel α)
    (hgL : LocallyOfFiniteType D.toOneStepDevissage.g) (hCq : C.IsQuasicoherent)
    (hCt : C.IsFiniteType)
    (hrec : @HasEtaleNeighborhoodCompleteDevissageAt D.toOneStepDevissage.Y S
      D.toOneStepDevissage.g hgL C hCq hCt D.y) :
    HasEtaleNeighborhoodCompleteDevissageAt f F x := by
  classical
  obtain ⟨U₁, V₁, h₁, hU₁, hV₁, hsq₁, hpt₁, hl₁, hq₁, hf₁, hC⟩ := hrec
  -- the neighbourhood of the base point, re-indexed at the image of `x`.
  let V₀ : EtaleNeighborhood S (f x) :=
    { scheme := V₁.scheme
      point := V₁.point
      toBase := V₁.toBase
      map_point := V₁.map_point.trans D.g_y }
  have hV₀ : V₀.IsElementary :=
    (EtaleNeighborhood.isElementary_iff V₀).mpr ((EtaleNeighborhood.isElementary_iff V₁).mp hV₁)
  -- Stacks 05HE: transport the one-step dévissage through the two neighbourhoods.
  obtain ⟨W, hW, A, hA, b, hbpt, hbsq, hl, hqA, htA, D', j, p, hj, hjg, hjy, -, -, -,
      hπpb, ⟨eG⟩⟩ :=
    exists_oneStepDevissageAt_of_etaleNeighborhood f F x D V₀ hV₀ U₁ hU₁ h₁ hsq₁ hpt₁
  refine exists_etaleNeighborhood_completeDevissageAt_of_etaleNeighborhood f F x A
    (V₀.comp W) b hA (hV₀.comp hW) hbsq hbpt hl hqA htA ?_
  -- replace the module on the closed subscheme of the transported dévissage by the inverse
  -- image of the old one, so that the comparison of the two is an equality.
  have := D.toOneStepDevissage.quasi_coherent_G
  have := D.toOneStepDevissage.finite_type_G
  obtain ⟨hpGq, hpGt⟩ := isQuasicoherent_isFiniteType_pullback p D.toOneStepDevissage.G
  exact glue_of_transportedDevissage f F x D r α hα C eC U₁ V₀ h₁ hsq₁ hpt₁ W hW A b hbpt
    hl hqA htA hl₁ hq₁ hf₁ (D'.ofClosedModuleIso _ hpGq hpGt eG.symm) j hj hjg hjy hπpb rfl hC

/-! ### The induction -/

/-- One step of the induction of **Stacks Project, Tag 05HR**: the conclusion holds at `x` as
soon as it holds at every situation of strictly smaller fibre-support dimension.

If `x` is not in the support of `F` the empty dévissage on the complement of the support serves.
Otherwise Stacks 05H6 produces a one-step dévissage after elementary étale neighbourhoods, the
conclusion is local for those, and Stacks 05HF produces the generically invertible map out of a
free module whose cokernel has strictly smaller fibre-support dimension — strictly smaller than
`d`, because the fibre-support dimension does not grow along the neighbourhoods. -/
private theorem step_hasEtaleNeighborhoodCompleteDevissageAt (d : WithBot ℕ∞)
    (ih : ∀ {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (x : X)
      (hl : LocallyOfFiniteType f) (hq : F.IsQuasicoherent) (hf : F.IsFiniteType),
      fiberSupportDim f F x < d →
        @HasEtaleNeighborhoodCompleteDevissageAt X S f hl F hq hf x)
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (F : X.Modules)
    [F.IsQuasicoherent] [F.IsFiniteType] (x : X) (hd : fiberSupportDim f F x = d) :
    HasEtaleNeighborhoodCompleteDevissageAt f F x := by
  classical
  by_cases hx : x ∈ SheafOfModules.supp F
  swap
  · exact exists_etaleNeighborhood_completeDevissageAt_of_notMem_supp f F x hx
  obtain ⟨U, V, k, hU, hV, hsq, hpt, hft, hq, hf, ⟨D⟩⟩ :=
    exists_etaleNeighborhood_oneStepDevissageAt f F x
      ((mem_supp_fiber_iff_mem_supp f F x).2 hx)
  have hdle : fiberSupportDim k ((Scheme.Modules.pullback U.toBase).obj F) U.point ≤ d :=
    (fiberSupportDim_le_of_etaleSquare f F x U V k hsq hft hq hf D).trans (le_of_eq hd)
  refine exists_etaleNeighborhood_completeDevissageAt_of_etaleNeighborhood f F x U V k hU hV
    hsq hpt hft hq hf ?_
  let : LocallyOfFiniteType k := hft
  let : ((Scheme.Modules.pullback U.toBase).obj F).IsQuasicoherent := hq
  let : ((Scheme.Modules.pullback U.toBase).obj F).IsFiniteType := hf
  obtain ⟨r, -, α, hα⟩ := exists_freeMap_isIso_genericFiber k
    ((Scheme.Modules.pullback U.toBase).obj F) (k U.point) D.toOneStepDevissage
    D.toOneStepDevissage.fiberGenericPoint
  obtain ⟨hcq, hct⟩ := isQuasicoherent_isFiniteType_cokernel D.toOneStepDevissage α
  have hsm : Smooth D.toOneStepDevissage.g := D.toOneStepDevissage.smooth
  let : Smooth D.toOneStepDevissage.g := hsm
  have hgL : LocallyOfFiniteType D.toOneStepDevissage.g := inferInstance
  have hlt := dim_support_cokernel_fiber_lt k ((Scheme.Modules.pullback U.toBase).obj F)
    (k U.point) D.toOneStepDevissage D.toOneStepDevissage.fiberGenericPoint α hα
  refine glue_of_oneStepDevissage k ((Scheme.Modules.pullback U.toBase).obj F) U.point D r
    α hα (cokernel α) (Iso.refl _) hgL hcq hct
    (ih D.toOneStepDevissage.g (cokernel α) D.y hgL hcq hct ?_)
  rw [fiberSupportDim_eq D.toOneStepDevissage.g (cokernel α) D.y D.g_y]
  exact lt_of_lt_of_le hlt hdle

/-- **Stacks Project, Tag 05HR.** A finite-type quasi-coherent module on a scheme locally of
finite type over `S` acquires a complete dévissage at any chosen point after elementary étale
neighbourhoods of that point and of its image.

The induction is a well-founded recursion on `AlgebraicGeometry.fiberSupportDim`, which takes
values in the well-founded order `WithBot ℕ∞`. -/
@[stacks 05HR]
theorem hasEtaleNeighborhoodCompleteDevissageAt {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] (x : X) :
    HasEtaleNeighborhoodCompleteDevissageAt f F x := by
  have key : ∀ d : WithBot ℕ∞, ∀ {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (x : X)
      (hl : LocallyOfFiniteType f) (hq : F.IsQuasicoherent) (hf : F.IsFiniteType),
      fiberSupportDim f F x = d → @HasEtaleNeighborhoodCompleteDevissageAt X S f hl F hq hf x := by
    intro d
    induction d using (wellFounded_lt (α := WithBot ℕ∞)).induction with
    | _ d ih =>
      exact fun g M y hl hq hft hdd =>
        @step_hasEtaleNeighborhoodCompleteDevissageAt d
          (fun c N z hl' hq' hf' hlt => ih _ hlt c N z hl' hq' hf' rfl) _ _ g hl M hq hft y hdd
  exact key _ f F x inferInstance inferInstance inferInstance rfl

end AlgebraicGeometry

end
