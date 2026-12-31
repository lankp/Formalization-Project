/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/CohenMacaulayRelativeDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.LocallyConstant.Basic
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.OpenLocus
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnMorphisms.Basic
public import SchemeTheory.MoreOnMorphisms.Defs
public import SchemeTheory.MoreOnMorphisms.FibreLocalRing
public import SchemeTheory.MoreOnMorphisms.Fibres
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Comparison
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Equidimensional
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.RelativeDimension
public import SchemeTheory.PropertiesOfSchemes.CohenMacaulay
public import SchemeTheory.PropertiesOfSchemes.CohenMacaulayCharacterization
public import SchemeTheory.Varieties.Defs.Dimension.Components
public import SchemeTheory.Varieties.Defs.Fibre

/-!
# Cohen–Macaulay fibres and relative dimension

Let `f : X ⟶ S` be a flat morphism of schemes locally of finite presentation with Cohen–Macaulay
fibres. The local dimension of the fibre at a point is a locally constant function on `X`, and `f`
has relative dimension `d` on the open and closed subscheme where this function is `d`.

## Main definitions

* `AlgebraicGeometry.relativeDimensionFunction`: the local dimension of the fibre as a locally
  constant function.
* `AlgebraicGeometry.relativeDimensionOpen`: the open subscheme where it is `d`.

## Main results

* `AlgebraicGeometry.relativeDimensionFunction_apply`: the value at a point.
* `AlgebraicGeometry.exists_clopen_relativeDimension`: the decomposition of `X`.
* `AlgebraicGeometry.relativeDimensionOpen_relativeDimension`: the relative dimension on each part.

## References

* [Stacks Project, Tag 02NM](https://stacks.math.columbia.edu/tag/02NM)
-/

public section

open CategoryTheory TopologicalSpace Function

universe u

namespace AlgebraicGeometry

namespace CohenMacaulayFiber

/-- For a morphism of affine schemes, the local ring of the fibre at the point given by a prime `q`
is Cohen–Macaulay if and only if the local ring at `q` of the fibre ring is. -/
private theorem fiberLocalRing_isMaximalCohenMacaulay_iff
    {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
    (hf : ∀ y : Spec (.of R), IsLocallyNoetherian
      ((Spec.map (CommRingCat.ofHom (algebraMap R T))).fiber y)) (q : PrimeSpectrum T) :
    let f : Spec (.of T) ⟶ Spec (.of R) :=
      Spec.map (CommRingCat.ofHom (algebraMap R T))
    IsCohenMacaulayLocalRing ((f.fiber (f q)).presheaf.stalk (f.asFiber q)) ↔
      Module.IsMaximalCohenMacaulay
        (Localization.AtPrime (q.asIdeal.map (Ideal.Quotient.mk
          ((q.asIdeal.under R).map (algebraMap R T)))))
        (Localization.AtPrime (q.asIdeal.map (Ideal.Quotient.mk
          ((q.asIdeal.under R).map (algebraMap R T))))) := by
  exact (isCohenMacaulayLocalRing_fiber_iff_affineFiberPoint hf q).trans
    (isMaximalCohenMacaulay_affineFiberPoint_iff hf q)

end CohenMacaulayFiber

/-- The local rings of the fibres of a morphism locally of finite type are Noetherian. -/
private instance isNoetherianRing_stalk_fiber {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (x : X) :
    IsNoetherianRing ((f.fiber (f x)).presheaf.stalk (f.asFiber x)) :=
  noetherianStalk_of_locallyNoetherian _ (isLocallyNoetherian_fiber_of_locallyOfFiniteType f _)

/-- For isomorphic morphisms locally of finite type, the local rings of the fibres at corresponding
points are Cohen–Macaulay at the same time. -/
private theorem fiberCM_iff_arrowIso {X S X' S' : Scheme.{u}} (f : X ⟶ S) (g : X' ⟶ S')
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] (e : Arrow.mk f ≅ Arrow.mk g) (x : X) :
    IsCohenMacaulayLocalRing ((f.fiber (f x)).presheaf.stalk (f.asFiber x)) ↔
      IsCohenMacaulayLocalRing
        ((g.fiber (g (e.hom.left x))).presheaf.stalk (g.asFiber (e.hom.left x))) :=
  (isCohenMacaulayLocalRing_fiber_iff_of_comp_eq g f e.hom.left e.hom.right e.hom.w x).symm

/-- Every point `x` has an affine open neighbourhood over an affine open neighbourhood of `f x`. -/
private lemma exists_affineOpens_le_preimage {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    ∃ (U : S.affineOpens) (V : X.affineOpens), V.1 ≤ f ⁻¹ᵁ U.1 ∧ x ∈ V.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.2.preimage f.continuous)
  exact ⟨⟨U, hU⟩, ⟨V, hV⟩, hVU, hxV⟩

/-- The restriction of a flat morphism to affine opens is flat. -/
private lemma flat_resLE {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] (U : S.affineOpens)
    (V : X.affineOpens) (e : V.1 ≤ f ⁻¹ᵁ U.1) : Flat (f.resLE U.1 V.1 e) := by
  have : IsAffine V.1.toScheme := V.2
  have : IsAffine U.1.toScheme := U.2
  rw [HasRingHomProperty.iff_of_isAffine (P := @Flat)]
  apply (RingHom.Flat.propertyIsLocal.respectsIso.arrow_mk_iso_iff
    (arrowResLEAppIso f U.1 V.1 e)).mpr
  let _ := (f.appLE U.1 V.1 e).hom.toAlgebra
  exact RingHom.flat_algebraMap_iff.mpr (f.flat_appLE U.2 V.2 e)

/-- If `f` is flat and its fibres are Cohen–Macaulay, the local rings of the fibres of the
restriction of `f` to an open subscheme are Cohen–Macaulay. -/
private lemma fiberCM_ι_comp {X S : Scheme.{u}} (f : X ⟶ S) [Flat f]
    [LocallyOfFinitePresentation f] (hCM : ∀ s : S, IsCohenMacaulay (f.fiber s)) (V : X.Opens)
    (x : V.toScheme) :
    IsCohenMacaulayLocalRing
      (((V.ι ≫ f).fiber ((V.ι ≫ f) x)).presheaf.stalk ((V.ι ≫ f).asFiber x)) :=
  let hf := isLocallyNoetherian_fiber_of_locallyOfFiniteType f
  have : IsNoetherianRing
      (((V.ι ≫ f).fiber (f (V.ι x))).presheaf.stalk ((V.ι ≫ f).asFiber x)) :=
    noetherianStalk_of_locallyNoetherian _
      (isLocallyNoetherian_fiber_of_locallyOfFiniteType (V.ι ≫ f) _)
  have : IsLocalRing
      (((V.ι ≫ f).fiber (f (V.ι x))).presheaf.stalk ((V.ι ≫ f).asFiber x)) :=
    LocallyRingedSpace.isLocalRing _ _
  (isCohenMacaulayLocalRing_fiber_iff_of_comp_eq f (V.ι ≫ f) V.ι (𝟙 S)
    (Category.comp_id _).symm x).mp
      ((isCohenMacaulay_iff_flat_and_fibers f hf).2 ⟨inferInstance, hCM⟩ (V.ι x)).2

/-- The restriction of `f` to affine opens is Cohen–Macaulay at every point if `f` is flat with
Cohen–Macaulay fibres. -/
private theorem cohenMacaulayAt_resLE
    {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f]
    (hCM : ∀ s : S, IsCohenMacaulay (f.fiber s))
    (U : S.affineOpens) (V : X.affineOpens) (e : V.1 ≤ f ⁻¹ᵁ U.1)
    (x : V.1.toScheme) :
    Scheme.Hom.IsCohenMacaulayAt (f.resLE U.1 V.1 e)
      (fun s => isLocallyNoetherian_fiber_of_locallyOfFiniteType (f.resLE U.1 V.1 e) s) x := by
  let p := f.resLE U.1 V.1 e
  have : Flat p := flat_resLE f U V e
  let g := V.1.ι ≫ f
  let E : Arrow.mk (p ≫ U.1.ι) ≅ Arrow.mk g :=
    Arrow.isoMk' (p ≫ U.1.ι) g (Iso.refl _) (Iso.refl _) (by simp [p, g])
  have : IsNoetherianRing
      (((p ≫ U.1.ι).fiber (U.1.ι (p x))).presheaf.stalk ((p ≫ U.1.ι).asFiber x)) :=
    noetherianStalk_of_locallyNoetherian _
      (isLocallyNoetherian_fiber_of_locallyOfFiniteType (p ≫ U.1.ι) _)
  have : IsLocalRing
      (((p ≫ U.1.ι).fiber (U.1.ι (p x))).presheaf.stalk ((p ≫ U.1.ι).asFiber x)) :=
    LocallyRingedSpace.isLocalRing _ _
  have hCMcomp : IsCohenMacaulayLocalRing
      (((p ≫ U.1.ι).fiber (U.1.ι (p x))).presheaf.stalk
        ((p ≫ U.1.ι).asFiber x)) := by
    simpa [E] using (fiberCM_iff_arrowIso (p ≫ U.1.ι) g E x).mpr (fiberCM_ι_comp f hCM V.1 x)
  have htarget := isCohenMacaulayLocalRing_fiber_iff_of_comp_eq (p ≫ U.1.ι) p (𝟙 _) U.1.ι
    (Category.id_comp _) x
  change IsFlatAt p.toLRSHom.toShHom x ∧
      IsCohenMacaulayLocalRing ((p.fiber (p x)).presheaf.stalk (p.asFiber x))
  exact ⟨(Flat.iff_flat_stalkMap p).mp inferInstance x, htarget.mp hCMcomp⟩

/-- Let `f` be flat and locally of finite presentation with Cohen–Macaulay fibres. On affine opens
the local rings of the fibres of the ring map of `f` are Cohen–Macaulay. -/
private theorem fiberRingCM_chart
    {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f]
    (hCM : ∀ s : S, IsCohenMacaulay (f.fiber s))
    (U : S.affineOpens) (V : X.affineOpens) (e : V.1 ≤ f ⁻¹ᵁ U.1)
    (x : V.1.toScheme) :
    let p := f.resLE U.1 V.1 e
    let q := (arrowIsoSpecΓOfIsAffine p).hom.left x
    letI : q.asIdeal.IsPrime := q.isPrime
    let R := Γ(U.1.toScheme, ⊤)
    let T := Γ(V.1.toScheme, ⊤)
    letI : Algebra R T := p.appTop.hom.toAlgebra
    Module.IsMaximalCohenMacaulay
      (Localization.AtPrime (q.asIdeal.map (Ideal.Quotient.mk
        ((q.asIdeal.under R).map (algebraMap R T)))))
      (Localization.AtPrime (q.asIdeal.map (Ideal.Quotient.mk
        ((q.asIdeal.under R).map (algebraMap R T))))) := by
  let p := f.resLE U.1 V.1 e
  have : IsAffine V.1.toScheme := V.2
  have : IsAffine U.1.toScheme := U.2
  let : Algebra Γ(U.1.toScheme, ⊤) Γ(V.1.toScheme, ⊤) := p.appTop.hom.toAlgebra
  let g : Spec (.of Γ(V.1.toScheme, ⊤)) ⟶ Spec (.of Γ(U.1.toScheme, ⊤)) :=
    Spec.map p.appTop
  let E := arrowIsoSpecΓOfIsAffine p
  let q := E.hom.left x
  have : LocallyOfFinitePresentation p := inferInstance
  have : LocallyOfFinitePresentation g :=
    LocallyOfFinitePresentation.SpecMap_iff p.appTop |>.mpr p.finitePresentation_appTop
  have : (q.asIdeal).IsPrime := q.isPrime
  have hCMp := cohenMacaulayAt_resLE f hCM U V e x
  have hCMg : IsCohenMacaulayLocalRing
      ((g.fiber (g q)).presheaf.stalk (g.asFiber q)) :=
    (fiberCM_iff_arrowIso p g E x).mp hCMp.2
  exact (CohenMacaulayFiber.fiberLocalRing_isMaximalCohenMacaulay_iff
    (hf := isLocallyNoetherian_fiber_of_locallyOfFiniteType g) q).mp hCMg

/-- The fibre dimension at a point does not change on restriction to opens of source and target. -/
private lemma fiberDimensionAt_resLE {X S : Scheme.{u}} (f : X ⟶ S) (U : S.Opens) (V : X.Opens)
    (e : V ≤ f ⁻¹ᵁ U) (x : V.toScheme) :
    topologicalKrullDimAt ((f.resLE U V e).fiber (f.resLE U V e x)) ((f.resLE U V e).asFiber x) =
      topologicalKrullDimAt (f.fiber (f (V.ι x))) (f.asFiber (V.ι x)) := by
  let p := f.resLE U V e
  calc
    _ = topologicalKrullDimAt ((p ≫ U.ι).fiber ((p ≫ U.ι) x)) ((p ≫ U.ι).asFiber x) :=
      (fiberDimensionAt_comp_embedding p U.ι U.ι.isOpenEmbedding.injective x).symm
    _ = topologicalKrullDimAt ((V.ι ≫ f).fiber ((V.ι ≫ f) x)) ((V.ι ≫ f).asFiber x) := by
      rw [Scheme.Hom.resLE_comp_ι]
    _ = _ := fiberDimensionAt_comp_openImmersion V.ι f x

/-- On affine opens the fibre dimension of `f` at a point is the relative dimension of the ring map
of `f` at the corresponding prime. -/
private theorem fiberDimensionAt_resLE_eq_relativeDimensionAt
    {X S : Scheme.{u}} (f : X ⟶ S) (U : S.affineOpens) (V : X.affineOpens)
    (e : V.1 ≤ f ⁻¹ᵁ U.1) (x : V.1.toScheme) :
    topologicalKrullDimAt (f.fiber (f (V.1.ι x))) (f.asFiber (V.1.ι x)) =
    let p := f.resLE U.1 V.1 e
    let E := arrowIsoSpecΓOfIsAffine p
    let q := E.hom.left x
    letI : q.asIdeal.IsPrime := q.isPrime
    letI := p.appTop.hom.toAlgebra
    Algebra.relativeDimensionAt (Γ(U.1.toScheme, ⊤)) q.asIdeal := by
  let p := f.resLE U.1 V.1 e
  have : IsAffine V.1.toScheme := V.2
  have : IsAffine U.1.toScheme := U.2
  let : Algebra Γ(U.1.toScheme, ⊤) Γ(V.1.toScheme, ⊤) := p.appTop.hom.toAlgebra
  let φ := p.appTop
  let g := Spec.map φ
  let E := arrowIsoSpecΓOfIsAffine p
  have : IsOpenImmersion E.hom.left := inferInstance
  have : IsOpenImmersion E.hom.right := inferInstance
  have h₁ := fiberDimensionAt_comp_embedding p E.hom.right
    E.hom.right.isOpenEmbedding.injective x
  let K (m : V.1.toScheme ⟶ Spec (.of Γ(U.1.toScheme, ⊤))) : WithBot ℕ∞ :=
    topologicalKrullDimAt (m.fiber (m x)) (m.asFiber x)
  have h₂ : K (p ≫ E.hom.right) = K (E.hom.left ≫ g) :=
    (congrArg K E.hom.w).symm
  have h₃ := fiberDimensionAt_comp_openImmersion E.hom.left g x
  have hIso : topologicalKrullDimAt (p.fiber (p x)) (p.asFiber x) =
      topologicalKrullDimAt (g.fiber (g (E.hom.left x))) (g.asFiber (E.hom.left x)) :=
    h₁.symm.trans (h₂.trans h₃)
  have h₆ := fiberDimensionAt_resLE f U.1 V.1 e x
  have hSpec := affine_fiberDimensionAt_eq φ (E.hom.left x)
  exact h₆.symm.trans (hIso.trans hSpec)

/-- The fibre dimension of a morphism locally of finite presentation at a point is a natural number.
-/
private lemma exists_nat_fiberDimensionAt {X S : Scheme.{u}}
    (f : X ⟶ S) [LocallyOfFinitePresentation f] (x : X) :
    ∃ n : ℕ, topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) =
      ((n : ℕ) : WithBot ℕ∞) := by
  obtain ⟨U', V', hVU, hxV⟩ := exists_affineOpens_le_preimage f x
  let _ := (f.appLE U'.1 V'.1 hVU).hom.toAlgebra
  have : Algebra.FinitePresentation Γ(S, U'.1) Γ(X, V'.1) :=
    f.finitePresentation_appLE U'.2 V'.2 hVU
  let q := V'.2.primeIdealOf ⟨x, hxV⟩
  have : q.asIdeal.IsPrime := q.isPrime
  obtain ⟨n, hn⟩ := Algebra.exists_relativeDimensionAt_eq_natCast
    Γ(S, U'.1) q.asIdeal
  refine ⟨n, ?_⟩
  rw [fiberDimensionAt_eq_relativeDimensionAt_chart f U' V' hVU x hxV]
  exact hn

/-- The fibre dimension of a morphism locally of finite presentation at a point, as a natural
number. -/
private noncomputable def fiberDimensionNat {X S : Scheme.{u}}
    (f : X ⟶ S) [LocallyOfFinitePresentation f] (x : X) : ℕ :=
  Classical.choose (exists_nat_fiberDimensionAt f x)

/-- The number `fiberDimensionNat f x` is the fibre dimension of `f` at `x`. -/
private theorem fiberDimensionNat_spec {X S : Scheme.{u}}
    (f : X ⟶ S) [LocallyOfFinitePresentation f] (x : X) :
    topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) =
      ((fiberDimensionNat f x : ℕ) : WithBot ℕ∞) :=
  by simpa only [fiberDimensionNat] using Classical.choose_spec (exists_nat_fiberDimensionAt f x)

/-- Over affine opens, the fibre dimension of a flat morphism locally of finite presentation with
Cohen–Macaulay fibres takes the value `d` on an open subset. -/
private lemma isOpen_setOf_fiberDimensionNat_eq {X S : Scheme.{u}} (f : X ⟶ S) [Flat f]
    [LocallyOfFinitePresentation f] (hCM : ∀ s : S, IsCohenMacaulay (f.fiber s))
    (U : S.affineOpens) (V : X.affineOpens) (hVU : V.1 ≤ f ⁻¹ᵁ U.1) (d : ℕ) :
    IsOpen {z : V.1.toScheme | fiberDimensionNat f (V.1.ι z) = d} := by
  let p := f.resLE U.1 V.1 hVU
  have : IsAffine V.1.toScheme := V.2
  have : IsAffine U.1.toScheme := U.2
  have : Flat p := flat_resLE f U V hVU
  let R := Γ(U.1.toScheme, ⊤)
  let T := Γ(V.1.toScheme, ⊤)
  let : Algebra R T := p.appTop.hom.toAlgebra
  let E := arrowIsoSpecΓOfIsAffine p
  let O : Set (PrimeSpectrum T) := {q |
    Module.IsMaximalCohenMacaulay
        (Localization.AtPrime (q.asIdeal.map (Ideal.Quotient.mk
          ((q.asIdeal.under R).map (algebraMap R T)))))
        (Localization.AtPrime (q.asIdeal.map (Ideal.Quotient.mk
          ((q.asIdeal.under R).map (algebraMap R T))))) ∧
      Algebra.relativeDimensionAt R q.asIdeal = d}
  have : Module.Flat R T := RingHom.flat_algebraMap_iff.mp p.flat_appTop
  have : Algebra.FinitePresentation R T :=
    RingHom.finitePresentation_algebraMap.mp p.finitePresentation_appTop
  have hset : {z : V.1.toScheme | fiberDimensionNat f (V.1.ι z) = d} = E.hom.left ⁻¹' O := by
    ext z
    have : (E.hom.left z).asIdeal.IsPrime := (E.hom.left z).isPrime
    have hrel : (fiberDimensionNat f (V.1.ι z) : WithBot ℕ∞) =
        Algebra.relativeDimensionAt R (E.hom.left z).asIdeal :=
      (fiberDimensionNat_spec f (V.1.ι z)).symm.trans
        (fiberDimensionAt_resLE_eq_relativeDimensionAt f U V hVU z)
    exact ⟨fun h => ⟨fiberRingCM_chart f hCM U V hVU z,
      hrel.symm.trans (congrArg (fun n : ℕ => (n : WithBot ℕ∞)) h)⟩,
      fun h => WithBot.coe_injective.comp (Nat.cast_injective (R := ℕ∞)) (hrel.trans h.2)⟩
  exact hset ▸ (Algebra.isOpen_setOf_isMaximalCohenMacaulay_fiber_and_relativeDimensionAt_eq
    R T d).preimage (Scheme.Hom.continuous E.hom.left)

/-- **Stacks 02NM.** For a flat morphism locally of finite presentation with Cohen–Macaulay fibres,
the locally constant function whose value at a point is the local dimension of the fibre. -/
@[stacks 02NM "relative dimension function"]
public noncomputable def relativeDimensionFunction
    {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f]
    (hCM : ∀ s : S, IsCohenMacaulay (f.fiber s)) : LocallyConstant X ℕ := by
  refine ⟨fiberDimensionNat f, IsLocallyConstant.iff_isOpen_fiber.2 fun d =>
    isOpen_iff_forall_mem_open.2 fun x hx => ?_⟩
  obtain ⟨U, V, hVU, hxV⟩ := exists_affineOpens_le_preimage f x
  refine ⟨V.1.ι '' {z | fiberDimensionNat f (V.1.ι z) = d}, ?_,
    V.1.ι.isOpenEmbedding.isOpenMap _ (isOpen_setOf_fiberDimensionNat_eq f hCM U V hVU d),
    ⟨⟨x, hxV⟩, hx, rfl⟩⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hz

/-- The value of `relativeDimensionFunction` at a point is the local dimension of the fibre at this
point. -/
@[stacks 02NM "pointwise relative dimension"]
public theorem relativeDimensionFunction_apply
    {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f]
    (hCM : ∀ s : S, IsCohenMacaulay (f.fiber s)) (x : X) :
    topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) =
      ((relativeDimensionFunction f hCM x : ℕ) : WithBot ℕ∞) := by
  unfold relativeDimensionFunction
  change topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) =
    ((fiberDimensionNat f x : ℕ) : WithBot ℕ∞)
  exact fiberDimensionNat_spec f x

/-- The open subscheme of the source where the relative dimension is `d`. -/
@[stacks 02NM "canonical dimension pieces"]
public def relativeDimensionOpen
    {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f]
    (hCM : ∀ s : S, IsCohenMacaulay (f.fiber s)) (d : ℕ) : X.Opens :=
  ⟨{x | relativeDimensionFunction f hCM x = d},
    (relativeDimensionFunction f hCM).isLocallyConstant.isOpen_fiber d⟩

/-- The subscheme where the relative dimension is `d` is open and closed. -/
@[stacks 02NM "canonical pieces are clopen"]
public theorem relativeDimensionOpen_isClopen
    {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f]
    (hCM : ∀ s : S, IsCohenMacaulay (f.fiber s)) (d : ℕ) :
    IsClopen (relativeDimensionOpen f hCM d : Set X) := by
  refine ⟨?_, (relativeDimensionFunction f hCM).isLocallyConstant.isOpen_fiber d⟩
  · rw [← isOpen_compl_iff]
    convert isOpen_iUnion (fun n : {n : ℕ // n ≠ d} =>
      (relativeDimensionFunction f hCM).isLocallyConstant.isOpen_fiber n) using 1
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hx
      refine ⟨⟨relativeDimensionFunction f hCM x, ?_⟩, rfl⟩
      intro h
      exact hx h
    · rintro ⟨⟨n, hn⟩, hx⟩ h
      exact hn (hx.symm.trans h)

/-- The subschemes where the relative dimension is constant cover the source. -/
@[stacks 02NM "canonical pieces cover"]
public theorem iSup_relativeDimensionOpen
    {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f]
    (hCM : ∀ s : S, IsCohenMacaulay (f.fiber s)) :
    ⨆ d : ℕ, relativeDimensionOpen f hCM d = ⊤ := by
  ext x
  rw [Opens.coe_iSup]
  simp only [Set.mem_iUnion]
  constructor
  · intro _
    trivial
  · intro _
    exact ⟨relativeDimensionFunction f hCM x, rfl⟩

/-- The subschemes where the relative dimension is `d` are disjoint for different `d`. -/
@[stacks 02NM "canonical pieces are disjoint"]
public theorem pairwise_disjoint_relativeDimensionOpen
    {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f]
    (hCM : ∀ s : S, IsCohenMacaulay (f.fiber s)) :
    Pairwise (Disjoint on relativeDimensionOpen f hCM) := by
  intro d d' hne
  change Disjoint (relativeDimensionOpen f hCM d) (relativeDimensionOpen f hCM d')
  apply TopologicalSpace.Opens.coe_disjoint.mp
  rw [Set.disjoint_left]
  intro x hx hx'
  change relativeDimensionFunction f hCM x = d at hx
  change relativeDimensionFunction f hCM x = d' at hx'
  exact hne (hx.symm.trans hx')

/-- On the subscheme where the relative dimension is `d`, the fibres have dimension `d` at every
point. -/
private lemma topologicalKrullDimAt_fiber_relativeDimensionOpen
    {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f]
    (hCM : ∀ s : S, IsCohenMacaulay (f.fiber s)) (d : ℕ) (s : S)
    (y : ((relativeDimensionOpen f hCM d).ι ≫ f).fiber s) :
    topologicalKrullDimAt (((relativeDimensionOpen f hCM d).ι ≫ f).fiber s) y =
      (d : WithBot ℕ∞) := by
  let U := relativeDimensionOpen f hCM d
  let g := U.ι ≫ f
  let x : U.toScheme := g.fiberι s y
  have hsx : g x = s := g.apply_fiberι s y
  have hsets : g ⁻¹' {s} = g ⁻¹' {g x} := by rw [hsx]
  let e : g.fiber s ≃ₜ g.fiber (g x) :=
    (g.fiberHomeo s).trans
      ((Homeomorph.setCongr hsets).trans (g.fiberHomeo (g x)).symm)
  have hey : e y = g.asFiber x := by
    apply (g.fiberι (g x)).isEmbedding.injective
    rfl
  have hedim := topologicalKrullDimAt_eq_of_homeomorph e y
  have hcomp := fiberDimensionAt_comp_openImmersion U.ι f x
  have hxU : (U.ι x) ∈ (relativeDimensionOpen f hCM d : Set X) := x.property
  have hvalue : relativeDimensionFunction f hCM (U.ι x) = d := hxU
  have hspec := relativeDimensionFunction_apply f hCM (U.ι x)
  have hlocal : topologicalKrullDimAt (g.fiber (g x)) (g.asFiber x) =
      (d : WithBot ℕ∞) := by
    exact hcomp.trans
      (hspec.trans (congrArg (fun n : ℕ => (n : WithBot ℕ∞)) hvalue))
  exact hedim.trans (congrArg (topologicalKrullDimAt (g.fiber (g x))) hey).symm |>.trans hlocal

/-- On the subscheme where the relative dimension is `d`, the morphism has relative dimension `d`.
-/
@[stacks 02NM "canonical pieces have pure relative dimension"]
public theorem relativeDimensionOpen_relativeDimension
    {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f]
    (hCM : ∀ s : S, IsCohenMacaulay (f.fiber s)) (d : ℕ) :
    RelativeDimension ((relativeDimensionOpen f hCM d).ι ≫ f) d := by
  let U := relativeDimensionOpen f hCM d
  let g := U.ι ≫ f
  let : LocallyOfFiniteType g := inferInstance
  intro s hs
  have hdim := topologicalKrullDimAt_fiber_relativeDimensionOpen f hCM d s
  refine ⟨?_, ?_⟩
  · let : LocallyOfFiniteType (g.fiberToSpecResidueField s) :=
      Scheme.Hom.locallyOfFiniteType_fiberToSpecResidueField g s
    apply equidimensional_of_topologicalKrullDimAt_eq
      (S.residueField s) (g.fiber s) (g.fiberToSpecResidueField s)
    exact hdim
  · let : LocallyOfFiniteType (g.fiberToSpecResidueField s) :=
      Scheme.Hom.locallyOfFiniteType_fiberToSpecResidueField g s
    let : Nonempty (g.fiber s) := hs
    have hglobal : topologicalKrullDim (g.fiber s) =
        ⨆ y : g.fiber s, topologicalKrullDimAt (g.fiber s) y := by
      rw [TopologicalSpace.topologicalKrullDim_eq_iSup_topologicalKrullDimAt]
    exact hglobal.trans ((iSup_congr hdim).trans iSup_const)

/-- **Stacks 02NM.** The source of a flat morphism locally of finite presentation with
Cohen–Macaulay fibres is the disjoint union of open and closed subschemes on which the morphism has
relative dimension `d`. -/
@[stacks 02NM]
public theorem exists_clopen_relativeDimension
    {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f]
    (hCM : ∀ s : S, IsCohenMacaulay (f.fiber s)) :
    ∃ U : ℕ → X.Opens,
      (∀ d : ℕ, IsClopen (U d : Set X)) ∧
      (iSup U = ⊤) ∧
      Pairwise (Disjoint on U) ∧
      (∀ d : ℕ, RelativeDimension ((U d).ι ≫ f) d) :=
  ⟨relativeDimensionOpen f hCM, relativeDimensionOpen_isClopen f hCM,
    iSup_relativeDimensionOpen f hCM, pairwise_disjoint_relativeDimensionOpen f hCM,
    relativeDimensionOpen_relativeDimension f hCM⟩

end AlgebraicGeometry

end
