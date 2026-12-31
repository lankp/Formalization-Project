/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/CohenMacaulay/FibreLocalRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.MoreOnMorphisms.Defs
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.MoreOnMorphisms.LocalRing

/-!
# Cohen–Macaulay local rings of the fibres

Being Cohen–Macaulay at a point of a fibre is invariant under open immersions into the source and
the target.  For a homomorphism of rings `R → T` and a prime `q` of `T` it means that the local ring
of `T / pT` at `q` is Cohen–Macaulay, where `p` is the preimage of `q`.

## Main definitions

* `AlgebraicGeometry.affineFiberSchemeIso`: the fibre of `Spec T ⟶ Spec R` over `p` is the spectrum
  of `κ(p) ⊗[R] T`.
* `AlgebraicGeometry.affineFiberPoint`: the prime of `κ(p) ⊗[R] T` given by a prime `q` of `T`.

## Main results

* `AlgebraicGeometry.isCohenMacaulayLocalRing_fiber_iff_affineFiberPoint`,
  `AlgebraicGeometry.isMaximalCohenMacaulay_affineFiberPoint_iff`: the description for rings.
* `AlgebraicGeometry.isCohenMacaulayLocalRing_fiber_iff_of_comp_eq`,
  `AlgebraicGeometry.isCohenMacaulayAt_iff_of_comp_eq`: the invariance under open immersions.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The fibre of `Spec T ⟶ Spec R` over a prime `p` is the spectrum of `κ(p) ⊗[R] T`.  See also
[EGA II, 1.5.4]. -/
noncomputable def affineFiberSchemeIso
    {R T : Type u} [CommRing R] [CommRing T] [Algebra R T] (p : PrimeSpectrum R) :
    (Spec.map (CommRingCat.ofHom (algebraMap R T))).fiber p ≅
      Spec (.of (p.asIdeal.Fiber T)) := by
  refine Limits.pullbackSymmetry _ _ ≪≫ ?_ ≪≫ pullbackSpecIso R p.asIdeal.ResidueField T
  refine Limits.pullback.congrHom
      (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of R) p).symm rfl ≪≫ ?_
  refine asIso <| Limits.pullback.map _ _ _ _
    (Spec.map <| (Scheme.Spec.residueFieldIso (.of R) p).inv) (𝟙 _) (𝟙 _) (by simp) (by simp)

/-- The prime of `κ(p) ⊗[R] T` given by a prime `q` of `T` over `p`. -/
noncomputable def affineFiberPoint
    {R T : Type u} [CommRing R] [CommRing T] [Algebra R T] (q : PrimeSpectrum T) :
    PrimeSpectrum ((PrimeSpectrum.comap (algebraMap R T) q).asIdeal.Fiber T) :=
  (affineFiberSchemeIso (R := R) (T := T)
    (PrimeSpectrum.comap (algebraMap R T) q)).hom.base
      ((Spec.map (CommRingCat.ofHom (algebraMap R T))).asFiber q)

/-- The local ring of the fibre at `q` is the localization of `κ(p) ⊗[R] T` at the prime given by
`q`. -/
noncomputable def affineFiberStalkRingEquiv
    {R T : Type u} [CommRing R] [CommRing T] [Algebra R T] (q : PrimeSpectrum T) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R T))
    let z := f.asFiber q
    (f.fiber (f q)).presheaf.stalk z ≃+*
      Localization.AtPrime (affineFiberPoint (R := R) q).asIdeal := by
  let p : PrimeSpectrum R := PrimeSpectrum.comap (algebraMap R T) q
  let f : Spec (.of T) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R T))
  let e := affineFiberSchemeIso (R := R) (T := T) p
  have : IsIso (e.hom.stalkMap (f.asFiber q)) :=
    (isIso_iff_isIso_stalkMap e.hom).mp inferInstance |>.2 _
  dsimp [f, affineFiberPoint, p]
  exact (asIso (e.hom.stalkMap (f.asFiber q))).commRingCatIsoToRingEquiv.symm.trans
    (Spec.stalkIso (.of (p.asIdeal.Fiber T))
      (e.hom.base (f.asFiber q))).commRingCatIsoToRingEquiv

/-- The preimage in `T` of the prime of `κ(p) ⊗[R] T` given by `q` is `q`. -/
theorem affineFiberPoint_comap
    {R T : Type u} [CommRing R] [CommRing T] [Algebra R T] (q : PrimeSpectrum T) :
    (affineFiberPoint (R := R) q).asIdeal.comap
      (Algebra.TensorProduct.includeRight : T →ₐ[R]
        ((PrimeSpectrum.comap (algebraMap R T) q).asIdeal.Fiber T)).toRingHom = q.asIdeal := by
  let p : PrimeSpectrum R := PrimeSpectrum.comap (algebraMap R T) q
  let f : Spec (.of T) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R T))
  let e := affineFiberSchemeIso (R := R) (T := T) p
  have hproj : e.hom ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : T →ₐ[R] p.asIdeal.Fiber T).toRingHom) =
      f.fiberι (f q) := by
    dsimp [e, affineFiberSchemeIso, Iso.trans]
    simp only [Category.assoc, pullbackSpecIso_hom_snd,
      Limits.pullback.congrHom_hom, Limits.pullback.map, Limits.pullback.lift_snd]
    simp only [Limits.pullback.lift_snd, Category.comp_id]
    change (Limits.pullbackSymmetry f ((Spec (.of R)).fromSpecResidueField p)).hom ≫
      Limits.pullback.snd ((Spec (.of R)).fromSpecResidueField p) f =
        Limits.pullback.fst f ((Spec (.of R)).fromSpecResidueField p)
    exact Limits.pullbackSymmetry_hom_comp_snd f _
  change (PrimeSpectrum.comap (Algebra.TensorProduct.includeRight :
    T →ₐ[R] p.asIdeal.Fiber T).toRingHom (e.hom.base (f.asFiber q))).asIdeal = q.asIdeal
  have hq : (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : T →ₐ[R] p.asIdeal.Fiber T).toRingHom)).base
        (e.hom.base (f.asFiber q)) = (f.fiberι (f q)).base (f.asFiber q) :=
    congrArg (fun k : Scheme.Hom _ _ ↦ k.base (f.asFiber q)) hproj
  exact congrArg PrimeSpectrum.asIdeal (hq.trans (Scheme.Hom.fiberι_asFiber f q))

/-- Let `Y` be a localization of `S` at a prime `q` over `p`.  Then `Y / pY` is the localization of
`S / pS` at `q`. -/
noncomputable def affineFiberRingEquiv (R : Type*) {S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (q : Ideal S) [q.IsPrime] (Y : Type*) [CommRing Y]
    [Algebra S Y] [IsLocalization.AtPrime Y q] [Algebra R Y] [IsScalarTower R S Y] :
    (Y ⧸ (q.under R).map (algebraMap R Y)) ≃ₐ[R]
      Localization.AtPrime (q.map (Ideal.Quotient.mk
        ((q.under R).map (algebraMap R S)))) := by
  have hLies : (q.map (Ideal.Quotient.mk ((q.under R).map (algebraMap R S)))).LiesOver q :=
    ⟨.trans (by simp [← RingHom.ker_eq_comap_bot, Ideal.map_comap_le])
      (Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective _).symm⟩
  have hsub := Ideal.algebraMapSubmonoid_primeCompl_of_liesOver_surjective
    (q.map (Ideal.Quotient.mk ((q.under R).map (algebraMap R S)))) q Ideal.Quotient.mk_surjective
  set I := (q.under R).map (algebraMap R S)
  refine (Ideal.quotientEquivAlgOfEq R (J := I.map (algebraMap S Y))
    (by rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq])).trans ?_
  have : IsLocalization (q.map (Ideal.Quotient.mk I)).primeCompl
      (Y ⧸ I.map (algebraMap S Y)) := hsub ▸ inferInstance
  have : IsScalarTower R (S ⧸ I) (Y ⧸ I.map (algebraMap S Y)) :=
    .of_algebraMap_eq fun r ↦ by
      change Ideal.Quotient.mk _ (algebraMap R Y r) =
        Ideal.Quotient.mk _ (algebraMap S Y (algebraMap R S r))
      rw [IsScalarTower.algebraMap_apply R S Y r]
  exact (IsLocalization.algEquiv (q.map (Ideal.Quotient.mk I)).primeCompl _
    (Localization.AtPrime (q.map (Ideal.Quotient.mk I)))).restrictScalars R

/-- The isomorphism between the quotients of the localizations at two equal primes. -/
noncomputable def quotientLocalizationAtPrimeCongr {A : Type*} [CommRing A]
    {I J : Ideal A} [I.IsPrime] [J.IsPrime] (h : I = J) {R : Type*} [CommRing R]
    [Algebra R A] (p : Ideal R) :
    (Localization.AtPrime I ⧸ p.map (algebraMap R (Localization.AtPrime I))) ≃ₐ[R]
      (Localization.AtPrime J ⧸ p.map (algebraMap R (Localization.AtPrime J))) := by
  subst h
  exact AlgEquiv.refl

/-- The localization of `κ(p) ⊗[R] T` at the prime given by `q` is the localization of `T / pT` at
`q`. -/
noncomputable def affineFiberPointRingEquiv
    {R T : Type u} [CommRing R] [CommRing T] [Algebra R T] (q : PrimeSpectrum T) :
    Localization.AtPrime (affineFiberPoint (R := R) (T := T) q).asIdeal ≃ₐ[R]
      Localization.AtPrime (q.asIdeal.map (Ideal.Quotient.mk
        ((q.asIdeal.under R).map (algebraMap R T)))) := by
  let p := (PrimeSpectrum.comap (algebraMap R T) q).asIdeal
  let qbar := affineFiberPoint (R := R) (T := T) q
  let r := qbar.asIdeal.comap
    (Algebra.TensorProduct.includeRight : T →ₐ[R] p.Fiber T).toRingHom
  let _ : qbar.asIdeal.IsPrime := qbar.isPrime
  let _ : r.IsPrime := Ideal.IsPrime.comap _
  have hr : r = q.asIdeal := affineFiberPoint_comap (R := R) (T := T) q
  let e₂ : (Localization.AtPrime r ⧸ (p.map (algebraMap R T)).map
      (algebraMap T (Localization.AtPrime r))) ≃ₐ[R]
      (Localization.AtPrime r ⧸ p.map (algebraMap R (Localization.AtPrime r))) :=
    Ideal.quotientEquivAlgOfEq R
      (I := (p.map (algebraMap R T)).map (algebraMap T (Localization.AtPrime r)))
      (J := p.map (algebraMap R (Localization.AtPrime r)))
      (by rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq])
  exact (Ideal.Fiber.algEquivAux₂ p qbar.asIdeal).trans (e₂.trans
    ((quotientLocalizationAtPrimeCongr hr p).trans
      (affineFiberRingEquiv R q.asIdeal (Localization.AtPrime q.asIdeal))))

/-- The localization of `κ(p) ⊗[R] T` at the prime given by `q` is Cohen–Macaulay if and only if the
localization of `T / pT` at `q` is. -/
theorem isMaximalCohenMacaulay_affineFiberPoint_iff
    {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
    (hf : ∀ y : Spec (.of R), IsLocallyNoetherian
      ((Spec.map (CommRingCat.ofHom (algebraMap R T))).fiber y)) (q : PrimeSpectrum T) :
    Module.IsMaximalCohenMacaulay
        (Localization.AtPrime (affineFiberPoint (R := R) (T := T) q).asIdeal)
        (Localization.AtPrime (affineFiberPoint (R := R) (T := T) q).asIdeal) ↔
      Module.IsMaximalCohenMacaulay
        (Localization.AtPrime (q.asIdeal.map (Ideal.Quotient.mk
          ((q.asIdeal.under R).map (algebraMap R T)))))
        (Localization.AtPrime (q.asIdeal.map (Ideal.Quotient.mk
          ((q.asIdeal.under R).map (algebraMap R T))))) := by
  let e := (affineFiberPointRingEquiv (R := R) (T := T) q).toRingEquiv
  have := hf (Spec.map (CommRingCat.ofHom (algebraMap R T)) q)
  have := isNoetherianRing_of_ringEquiv _ (affineFiberStalkRingEquiv (R := R) (T := T) q)
  have := isNoetherianRing_of_ringEquiv _ e
  have := e.isLocalRing
  exact Module.isMaximalCohenMacaulay_self_iff_of_ringEquiv e

/-- The local ring of the fibre of `Spec T ⟶ Spec R` at `q` is Cohen–Macaulay if and only if the
localization of `κ(p) ⊗[R] T` at the prime given by `q` is. -/
theorem isCohenMacaulayLocalRing_fiber_iff_affineFiberPoint
    {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
    (hf : ∀ y : Spec (.of R), IsLocallyNoetherian
      ((Spec.map (CommRingCat.ofHom (algebraMap R T))).fiber y)) (q : PrimeSpectrum T) :
    IsCohenMacaulayLocalRing
      (((Spec.map (CommRingCat.ofHom (algebraMap R T))).fiber
        ((Spec.map (CommRingCat.ofHom (algebraMap R T))) q)).presheaf.stalk
          ((Spec.map (CommRingCat.ofHom (algebraMap R T))).asFiber q)) ↔
      Module.IsMaximalCohenMacaulay
        (Localization.AtPrime (affineFiberPoint (R := R) (T := T) q).asIdeal)
        (Localization.AtPrime (affineFiberPoint (R := R) (T := T) q).asIdeal) := by
  let e := affineFiberStalkRingEquiv (R := R) (T := T) q
  have := hf (Spec.map (CommRingCat.ofHom (algebraMap R T)) q)
  have := isNoetherianRing_of_ringEquiv _ e
  exact (isCohenMacaulayLocalRing_iff_of_ringEquiv e).trans
    (isCohenMacaulayLocalRing_iff_isMaximalCohenMacaulay _)

/-- Let `k` be an open immersion with `k z = w`.  Then the local ring at `z` is Cohen–Macaulay if
and only if the local ring at `w` is. -/
theorem isCohenMacaulayLocalRing_stalk_iff_of_isOpenImmersion {A B : Scheme.{u}} (k : A ⟶ B)
    [IsOpenImmersion k] {z : A} {w : B} (h : k z = w) [IsNoetherianRing (A.presheaf.stalk z)]
    [IsNoetherianRing (B.presheaf.stalk w)] :
    IsCohenMacaulayLocalRing (A.presheaf.stalk z) ↔
      IsCohenMacaulayLocalRing (B.presheaf.stalk w) := by
  subst h
  exact (isCohenMacaulayLocalRing_iff_of_ringEquiv
    (asIso (k.stalkMap z)).commRingCatIsoToRingEquiv).symm

/-- Let `i ≫ f = g ≫ j` with open immersions `i` and `j`.  Then `f` is flat at `i x` if and only if
`g` is flat at `x`. -/
theorem isFlatAt_iff_of_comp_eq {X S U V : Scheme.{u}} (f : X ⟶ S) (g : U ⟶ V) (i : U ⟶ X)
    (j : V ⟶ S) [IsOpenImmersion i] [IsOpenImmersion j] (h : i ≫ f = g ≫ j) (x : U) :
    IsFlatAt f.toLRSHom.toShHom (i x) ↔ IsFlatAt g.toLRSHom.toShHom x := by
  have key : ∀ k : U ⟶ S, i ≫ f = k →
      (((i ≫ f).stalkMap x).hom.Flat ↔ (k.stalkMap x).hom.Flat) := by
    rintro _ rfl
    rfl
  have := key _ h
  rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at this
  change ((i.stalkMap x).hom.comp (f.stalkMap (i x)).hom).Flat ↔
    ((g.stalkMap x).hom.comp (j.stalkMap (g x)).hom).Flat at this
  rw [RingHom.Flat.comp_iff_of_bijective_left
      (ConcreteCategory.bijective_of_isIso (i.stalkMap x)),
    RingHom.Flat.comp_iff_of_bijective_right
      (ConcreteCategory.bijective_of_isIso (j.stalkMap (g x)))] at this
  exact this

/-- Let `i ≫ f = g ≫ j` with open immersions `i` and `j`.  Then the local ring at `i x` of the fibre
of `f` is Cohen–Macaulay if and only if the local ring at `x` of the fibre of `g` is. -/
theorem isCohenMacaulayLocalRing_fiber_iff_of_comp_eq {X S U V : Scheme.{u}} (f : X ⟶ S)
    (g : U ⟶ V) (i : U ⟶ X) (j : V ⟶ S) [IsOpenImmersion i] [IsOpenImmersion j]
    (h : i ≫ f = g ≫ j) (x : U)
    [IsNoetherianRing ((f.fiber (f (i x))).presheaf.stalk (f.asFiber (i x)))]
    [IsNoetherianRing ((g.fiber (g x)).presheaf.stalk (g.asFiber x))] :
    IsCohenMacaulayLocalRing ((f.fiber (f (i x))).presheaf.stalk (f.asFiber (i x))) ↔
      IsCohenMacaulayLocalRing ((g.fiber (g x)).presheaf.stalk (g.asFiber x)) := by
  have key : ∀ k : U ⟶ S, i ≫ f = k →
      Ideal.map ((i ≫ f).stalkMap x).hom (IsLocalRing.maximalIdeal (S.presheaf.stalk (f (i x)))) =
        Ideal.map (k.stalkMap x).hom (IsLocalRing.maximalIdeal (S.presheaf.stalk (k x))) := by
    rintro _ rfl
    rfl
  have hI : Ideal.map (g.stalkMap x).hom (IsLocalRing.maximalIdeal (V.presheaf.stalk (g x))) =
      Ideal.map (i.stalkMap x).hom (Ideal.map (f.stalkMap (i x)).hom
        (IsLocalRing.maximalIdeal (S.presheaf.stalk (f (i x))))) := by
    rw [map_map_stalkMap_maximalIdeal_eq, key _ h, ← IsLocalRing.map_maximalIdeal_of_surjective _
      (ConcreteCategory.bijective_of_isIso (j.stalkMap (g x))).2]
    exact map_map_stalkMap_maximalIdeal_eq g j x
  exact isCohenMacaulayLocalRing_iff_of_ringEquiv
    ((quotientStalkEquivFiberStalk f (i x)).symm.trans
      ((Ideal.quotientEquiv _ _ (asIso (i.stalkMap x)).commRingCatIsoToRingEquiv hI).trans
        (quotientStalkEquivFiberStalk g x)))

/-- Let `i ≫ f = g ≫ j` with open immersions `i` and `j`.  Then `f` is Cohen–Macaulay at `i x` if
and only if `g` is Cohen–Macaulay at `x`. -/
theorem isCohenMacaulayAt_iff_of_comp_eq {X S U V : Scheme.{u}} (f : X ⟶ S) (g : U ⟶ V)
    (i : U ⟶ X) (j : V ⟶ S) [IsOpenImmersion i] [IsOpenImmersion j] (h : i ≫ f = g ≫ j)
    (hf : ∀ y : S, IsLocallyNoetherian (f.fiber y)) (hg : ∀ y : V, IsLocallyNoetherian (g.fiber y))
    (x : U) :
    Scheme.Hom.IsCohenMacaulayAt f hf (i x) ↔ Scheme.Hom.IsCohenMacaulayAt g hg x :=
  have := hf (f (i x))
  have := hg (g x)
  and_congr (isFlatAt_iff_of_comp_eq f g i j h x)
    (isCohenMacaulayLocalRing_fiber_iff_of_comp_eq f g i j h x)

/-- The local rings of a locally Noetherian scheme are Noetherian. -/
theorem noetherianStalk_of_locallyNoetherian {Y : Scheme.{u}} (y : Y)
    (h : IsLocallyNoetherian Y) : IsNoetherianRing (Y.presheaf.stalk y) :=
  inferInstance

end AlgebraicGeometry
