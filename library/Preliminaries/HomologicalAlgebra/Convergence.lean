/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/SpectralSequence/Convergence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.InducedFiltration
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.PageComplex
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.StablePage
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.Convergence
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Canonical
public import Preliminaries.Categories.Subobject.Butterfly
public import Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.PageInfinity
public import Preliminaries.HomologicalAlgebra.Filtration.GradedPieces
import Preliminaries.Tags.StacksAttribute

/-!
# The convergence identification `E_∞^{p,q} ≅ gr^p H^{p+q}`

For a filtered complex `(K^•, F)` of an abelian category whose filtration is finite in each
degree, the infinity page of its spectral sequence is the associated graded object of the
filtration induced on cohomology:
`E_∞^{p,q} ≅ gr^p H^{p+q}(K^•)`.

This is the datum a spectral sequence needs in order to *abut* to its cohomology, in the sense of
`DCAG.Cohomology.Leray.FirstQuadrantAbutment.gradedIso` and of
`DCAG.Cohomology.Leray.FunctorialFirstQuadrantAbutsTo.gradedIso`; it is the one field of those
structures that is not a formal consequence of the others.

## Main results

* `CochainComplex.Filtered.pageIsoGrAt` and `CochainComplex.Filtered.pageInfinityIsoGrAt`: the
  same identification with the stable page `R` supplied rather than chosen, together with the
  equation `CochainComplex.Filtered.π_pageIsoGrAt` characterising it.

## Implementation notes

The two halves of the proof, and why they are the two halves:

* *The stable page is a subquotient of the filtration of `H^n`.* [Stacks, Tag 012Q]
  (`CochainComplex.exists_epi_gradedPiece_homology_of_isGLB_isLUB`) exhibits `gr^pH^n(K^•)` only
  as a quotient of a subobject of `Z_∞^{p,q}/B_∞^{p,q}`, and [Stacks, Tag 012V]
  (`CochainComplex.exists_iso_stablePage_iff_and_isGLB_isLUB_inducedFiltration_iff`) says that
  the comparison is an isomorphism *exactly* when the inclusions (012S) and (012T) are
  equalities.  Those equalities are what degreewise finiteness buys: they are the fourth
  conclusion of [Stacks, Tag 012W]
  (`CochainComplex.isBounded_and_converges_of_isDegreewiseFinite`).  So the identification with
  the graded piece is obtained by discharging (012S) and (012T), not by building a map out of
  the subquotient by hand.
* *The infinity page is the stable page.*  `E_∞^{p,q}` is Riou's `pageInfinity`, the page
  `E_{rMin}^{p,q}` once all differentials into and out of `(p, q)` have vanished; degreewise
  finiteness makes the relevant page objects *themselves* vanish for `r ≫ 0`, because
  `Z_r^{p+r,q-r+1} = 0` once `F^{p+r}K^{n+1} = 0`, and `Z_r^{p-r,q+r-1} = D_r^{p-r,q+r-1}` once
  `F^{p-r}K^{n-1} = F^{p-r+1}K^{n-1} = K^{n-1}`.  That is
  `hasPageInfinityAt_of_isDegreewiseFinite`, and `SpectralSequence.pageInfinityIso` then moves
  `E_∞^{p,q}` onto the stable page.

The page `E_r^{p,q}` of `CochainComplex.Filtered.spectralSequenceFunctor` is the subquotient
`Z_r^{p,q}/(D_r^{p,q} ⊓ Z_r^{p,q})` *definitionally* (`CochainComplex.Filtered.pageIso` is the
identity), and `(FilteredObject.gr p).obj A` is `cokernel (A.filtration.step (succHom p))`
definitionally; so both ends of the chain of isomorphisms need no transport.  The one piece of
genuine subobject bookkeeping in between is `exists_cokernelIso_sup`: the stable page is
`(Ker d^n ⊓ F^pK^n)/(Ker d^n ⊓ F^{p+1}K^n ⊔ Im d^{n-1} ⊓ F^pK^n)`, whereas (012S) and (012T) are
stated for the numerator and denominator with `F^{p+1}K^n` adjoined to both, and adjoining a
subobject of the denominator to both does not change the quotient.  This is the degenerate case
`B = ⊤` of the butterfly lemma `CategoryTheory.Subobject.exists_iso_butterfly`, proved here
directly because the rewriting of the butterfly's four joins into this shape is longer than the
proof.

`exists_cokernelIso_sup` and `exists_cokernel_preComp_iso` each return their isomorphism
together with the equation characterising it, rather than only its existence, so that the links
of the chain are data; the same is done for [Stacks, Tag 012Q] and [Stacks, Tag 012V] in
`StacksFrontier/Algebra/Homology/SpectralSequence/FilteredComplex/Basic.lean`
(`CochainComplex.stablePageIsoGradedPiece` and its uniqueness).  What is still missing before the
chain can be made *natural* in the filtered complex is listed at the end of these notes.

`exists_cokernelIso_sup`, `cokernelOfLEIso` and `exists_cokernel_preComp_iso` also occur, private,
in `StacksFrontier/Homology/DerivedComplete/FilteredCompletionTruncation.lean` and
`StacksFrontier/Homology/DerivedComplete/FilteredCompletionModel.lean`, whose
`converges_of_filtrationSubobject_finite` is the same (012Q, 012V, 012W) assembly stopping one
step short of `pageInfinity`.  They are repeated rather than imported because those files belong
to the adic derived-completion development and carry `ModuleCat` and `DerivedCategory` with them,
which the spectral-sequence foundations -- and hence every consumer of the abutment datum --
must not depend on.  The right cleanup is for those files to import this file.

*What naturality needs, and what it does not.*  `pageInfinityIsoGr` is a composite of seven
isomorphisms, and three things stood between it and a naturality statement.  Two were real and are
settled here.  The page identification `hE` is an unconstrained family of isomorphisms at this
generality, so no square through it commutes for a reason; the natural statement therefore belongs
at `CochainComplex.filteredSpectralSequence` -- that is, at
`CochainComplex.Filtered.spectralSequenceFunctor` -- where `hE` is
`FilteredComplexSpectralSequence.eIso` and every component of it is an identity.  And the stable
page has to be *common* to the two filtered complexes, since
`CategoryTheory.SpectralSequence.Hom.mapPageInfinity_eq` compares them on a single page, whereas
`exists_stable_page` chooses one at each; `IsStableFrom` names the property so that the page can be
supplied, and `IsStableFrom.mono` makes a common page out of a maximum.

The third was the functoriality of the subobject bookkeeping: for `φ : K^• ⟶ L^•` there is no map
`Z_∞^{p, q}(K) ⟶ Z_∞^{p, q}(L)`, and none of the commuting squares of quotients of
`Subobject.ofLE` that carrying the chain link by link would need.  It turns out not to be needed.
`π_pageIsoGrAt` pins the whole composite by one equation, and both sides of that equation live on
`Z_R^{p, q}`, on `Z^n(K^•)` and on `H^n(K^•)` -- objects a morphism of filtered complexes acts on.
Cancelling the epimorphism `cokernel.π` on the source and the monomorphism
`F^pH^n(L^•) ⟶ H^n(L^•)` on the target turns the naturality square into the commuting square of
`φ` over `K^n ⟶ L^n`.  That is `canonicalPageIsoGr_naturality`; the stable cycles never appear.

## References

* [Stacks Project, Tag 012P](https://stacks.math.columbia.edu/tag/012P)
* [Stacks Project, Tag 012Q](https://stacks.math.columbia.edu/tag/012Q)
* [Stacks Project, Tag 012V](https://stacks.math.columbia.edu/tag/012V)
* [Stacks Project, Tag 012W](https://stacks.math.columbia.edu/tag/012W)
-/

@[expose] public section

universe v u

open CategoryTheory CategoryTheory.Limits Opposite
open CochainComplex FilteredComplexSpectralSequence

namespace CochainComplex.Filtered

variable {C : Type u} [Category.{v} C] [Abelian C]

/-! ### Degreewise finiteness, in terms of the degreewise filtration subobjects -/

section Filtration

variable (K : Filtered C) (F : ∀ (_p n : ℤ), Subobject (K.X.X n))
  (hF : ∀ p n : ℤ, F p n = Subobject.mk ((K.filtration.ι.app (op p)).f n))

include hF

/-- A degreewise filtration by subcomplexes is decreasing. -/
private lemma F_antitone (p p' n : ℤ) (h : p ≤ p') : F p' n ≤ F p n := by
  rw [hF p' n, hF p n]
  exact filtrationSubobject_antitone K p p' n h

end Filtration

/-! ### Quotients of nested subobjects -/

/-- Equal pairs of nested subobjects have the same quotient. -/
noncomputable def cokernelOfLEIso {X : C} {U V U' V' : Subobject X}
    (h : U ≤ V) (h' : U' ≤ V') (hU : U = U') (hV : V = V') :
    cokernel (Subobject.ofLE U V h) ≅ cokernel (Subobject.ofLE U' V' h') := by
  subst hU; subst hV; exact Iso.refl _

/-- **A class is unchanged by `cokernelOfLEIso`.** The transport along `U = U'`, `V = V'` carries
the class of a generator `k` of the numerator to the class of any generator `k'` agreeing with it
over the ambient object.  This is the form in which the three equality transports of the
convergence chain are crossed by the characterising equations of the links on either side of
them. -/
@[reassoc]
lemma comp_π_cokernelOfLEIso {X : C} {U V U' V' : Subobject X}
    (h : U ≤ V) (h' : U' ≤ V') (hU : U = U') (hV : V = V') {T : C}
    (k : T ⟶ (V : C)) (k' : T ⟶ (V' : C)) (hk : k ≫ V.arrow = k' ≫ V'.arrow) :
    k ≫ cokernel.π (Subobject.ofLE U V h) ≫ (cokernelOfLEIso h h' hU hV).hom =
      k' ≫ cokernel.π (Subobject.ofLE U' V' h') := by
  subst hU
  subst hV
  obtain rfl : k = k' := (cancel_mono V.arrow).1 hk
  simp [cokernelOfLEIso]

/-- **`cokernelOfLEIso` with the numerator unchanged does not move the projection.**  The special
case of `comp_π_cokernelOfLEIso` in which only the denominator is transported, which is the shape
of the first and the last transport of the convergence chain. -/
@[reassoc]
lemma π_cokernelOfLEIso {X : C} {U V U' : Subobject X} (h : U ≤ V) (h' : U' ≤ V) (hU : U = U') :
    cokernel.π (Subobject.ofLE U V h) ≫ (cokernelOfLEIso h h' hU rfl).hom =
      cokernel.π (Subobject.ofLE U' V h') := by
  simpa using comp_π_cokernelOfLEIso h h' hU rfl (𝟙 _) (𝟙 _) rfl

/-- **Adjoining a subobject of the denominator to both terms does not change the quotient.** If
`U/W` is a subquotient of `X` and `W' ⊓ U ≤ W`, then `U/W ≅ (U ⊔ W')/(W ⊔ W')`.  This is the
degenerate case `B = ⊤` of the butterfly lemma.

The isomorphism is returned together with the equation characterising it -- it is the descent of
the inclusion `U ⟶ U ⊔ W'` -- so that it is *data* and not merely available: the two numerators
have a common generator, and the isomorphism is the unique one compatible with it. -/
lemma exists_cokernelIso_sup {X : C} (W U W' : Subobject X)
    (hW : W ≤ U) (hW' : W' ⊓ U ≤ W) :
    ∃ e : cokernel (Subobject.ofLE W U hW) ≅
        cokernel (Subobject.ofLE (W ⊔ W') (U ⊔ W') (sup_le_sup_right hW W')),
      cokernel.π (Subobject.ofLE W U hW) ≫ e.hom =
        Subobject.ofLE U (U ⊔ W') le_sup_left ≫
          cokernel.π (Subobject.ofLE (W ⊔ W') (U ⊔ W') (sup_le_sup_right hW W')) := by
  let j := Subobject.ofLE W U hW
  let j' := Subobject.ofLE (W ⊔ W') (U ⊔ W') (sup_le_sup_right hW W')
  let v := Subobject.ofLE U (U ⊔ W') le_sup_left
  have hv : v ≫ (U ⊔ W').arrow = U.arrow := Subobject.ofLE_arrow _
  have : Mono (v ≫ (U ⊔ W').arrow) := by rw [hv]; infer_instance
  have : Epi (v ≫ cokernel.π j') :=
    Subobject.epi_comp_cokernel_π (Y := W') j' (Subobject.ofLE_arrow _) v
      (by simp only [hv, Subobject.mk_arrow]; exact le_rfl) le_sup_right
  have hi : (W ⊔ W') ⊓ U = W := by
    rwa [sup_inf_assoc_of_le _ hW, sup_eq_left]
  obtain ⟨e, he⟩ := Subobject.exists_iso_cokernel_of_factors_iff j
    (Subobject.ofLE_arrow _) j' (Subobject.ofLE_arrow _) (𝟙 _) v
    (fun {T} g => by
      simp only [Category.id_comp, hv]
      refine ⟨Subobject.factors_of_le _ le_sup_left, fun h => ?_⟩
      have hh := (Subobject.inf_factors (g ≫ U.arrow)).2 ⟨h, Subobject.factors_comp_arrow _⟩
      rwa [hi] at hh)
  exact ⟨e, by simpa only [Category.id_comp] using he⟩

/-- **The isomorphism of `exists_cokernelIso_sup`, as data.**  The convergence chain is assembled
below out of named isomorphisms rather than chosen ones, so that the equation characterising each
link is attached to the link itself; this is the first of them. -/
noncomputable def cokernelIsoSup {X : C} (W U W' : Subobject X)
    (hW : W ≤ U) (hW' : W' ⊓ U ≤ W) :
    cokernel (Subobject.ofLE W U hW) ≅
      cokernel (Subobject.ofLE (W ⊔ W') (U ⊔ W') (sup_le_sup_right hW W')) :=
  (exists_cokernelIso_sup W U W' hW hW').choose

/-- The equation characterising `cokernelIsoSup`: it is the descent of `U ⟶ U ⊔ W'`. -/
@[reassoc]
lemma π_cokernelIsoSup {X : C} (W U W' : Subobject X) (hW : W ≤ U) (hW' : W' ⊓ U ≤ W) :
    cokernel.π (Subobject.ofLE W U hW) ≫ (cokernelIsoSup W U W' hW hW').hom =
      Subobject.ofLE U (U ⊔ W') le_sup_left ≫
        cokernel.π (Subobject.ofLE (W ⊔ W') (U ⊔ W') (sup_le_sup_right hW W')) :=
  (exists_cokernelIso_sup W U W' hW hW').choose_spec

/-- **The graded piece `Im h/Im(g ≫ f)` computed by `image.preComp`, as a quotient of image
subobjects.**  The last link of the convergence chain: `gr^pH^n(K^•)` is presented by
`image.preComp` on the (012V) side and by a quotient of two steps of the induced filtration on the
`FilteredObject.gr` side, and the two presentations differ only by `imageSubobjectIso`. -/
noncomputable def cokernelPreCompIso {X Y Z : C} (g : X ⟶ Y) (f : Y ⟶ Z) :
    cokernel (image.preComp g f) ≅
      cokernel (Subobject.ofLE _ _ (imageSubobject_comp_le g f)) :=
  cokernel.mapIso _ _ (imageSubobjectIso (g ≫ f)).symm (imageSubobjectIso f).symm (by
    rw [← cancel_mono (imageSubobject f).arrow]; simp)

/-- The equation characterising `cokernelPreCompIso`: it is compatible with the two projections
from `Im f`. -/
@[reassoc]
lemma π_cokernelPreCompIso {X Y Z : C} (g : X ⟶ Y) (f : Y ⟶ Z) :
    cokernel.π (image.preComp g f) ≫ (cokernelPreCompIso g f).hom =
      (imageSubobjectIso f).inv ≫
        cokernel.π (Subobject.ofLE _ _ (imageSubobject_comp_le g f)) := by
  simp [cokernelPreCompIso, cokernel.mapIso]

/-! ### Stabilisation and convergence

Throughout this section the spectral sequence is presented as in [Stacks, Tag 012W]: by an
isomorphism `hE` of each page with the subquotient `Z_r^{p,q}/(D_r^{p,q} ⊓ Z_r^{p,q})` of `K^n`.
This is the presentation in which [Stacks, Tag 012M]
(`CochainComplex.exists_cohomologicalSpectralSequence`), [Stacks, Tag 012W] and [Stacks, Tag 0132]
(`HomologicalComplex₂.isBounded_and_converges_totalFiltration₁`,
`HomologicalComplex₂.isBounded_and_converges_totalFiltration₂`) all state their conclusions, so a
consumer which has already invoked one of those has the data to hand; the specialisations at the
end of the file discharge it for `CochainComplex.Filtered.spectralSequenceFunctor`. -/

/-- **`R` is a stable page for the bidegree `(p, q)`**: the filtration of `K^{n + 1}` has reached
zero at `p + r` and that of `K^{n - 1}` is still everything at `p - r + 1`, for every `r ≥ R`.
These are the two conditions under which the page `E_r^{p,q}` is the subquotient of `K^n` cut out
by the right-hand sides of (012S) and (012T), and under which all the differentials into and out
of `(p, q)` vanish.

Naming the property, rather than only asserting that some `R` has it (`exists_stable_page`), is
what makes the convergence chain usable *between* two filtered complexes:
`CategoryTheory.SpectralSequence.Hom.mapPageInfinity_eq` compares two spectral sequences on a
single page, and a page chosen separately at each of them is no such page.  The property is
inherited by every larger index (`IsStableFrom.mono`), so a common stable page for two filtered
complexes is a maximum. -/
def IsStableFrom (K : Filtered C) (F : ∀ (_p n : ℤ), Subobject (K.X.X n)) (p q R : ℤ) : Prop :=
  1 ≤ R ∧ (∀ r : ℤ, R ≤ r → F (p + r) (p + q + 1) = ⊥) ∧
    (∀ r : ℤ, R ≤ r → F (p - r + 1) (p + q - 1) = ⊤)

namespace IsStableFrom

variable {K : Filtered C} {F : ∀ (_p n : ℤ), Subobject (K.X.X n)} {p q R R' : ℤ}

/-- A stable page is in particular a non-negative page index. -/
lemma zero_le (h : IsStableFrom K F p q R) : 0 ≤ R := zero_le_one.trans h.1

/-- At a stable page the filtration of `K^{n + 1}` has reached zero: this is the right-hand side
of (012S). -/
lemma eq_bot (h : IsStableFrom K F p q R) : F (p + R) (p + q + 1) = ⊥ := h.2.1 R le_rfl

/-- At a stable page the filtration of `K^{n - 1}` is still everything: this is the right-hand
side of (012T). -/
lemma eq_top (h : IsStableFrom K F p q R) : F (p - R + 1) (p + q - 1) = ⊤ := h.2.2 R le_rfl

end IsStableFrom

section StablePage

variable {K : Filtered C} {F : ∀ (_p n : ℤ), Subobject (K.X.X n)}
  (hF : ∀ p n : ℤ, F p n = Subobject.mk ((K.filtration.ι.app (op p)).f n))
  {Z : ∀ (_r _p n : ℤ), Subobject (K.X.X n)}
  (hZ : ∀ r p n : ℤ, Z r p n =
    F p n ⊓ (Subobject.pullback (K.X.d n (n + 1))).obj (F (p + r) (n + 1)))
  {D : ∀ (_r _p n : ℤ), Subobject (K.X.X n)}
  (hD : ∀ r p n : ℤ, D r p n = Z (r - 1) (p + 1) n ⊔
    (Subobject.«exists» (K.X.d (n - 1) n)).obj (Z (r - 1) (p - r + 1) (n - 1)))
  {p q R : ℤ} (hR : IsStableFrom K F p q R)

include hZ hR

/-- **At a stable page the cycles are the cycles of `K^•` lying in `F^pK^n`**: the right-hand side
of (012S).  The vanishing `F^{p + R}K^{n + 1} = 0` turns the preimage condition cutting out
`Z_R^{p,q}` into the condition that the differential vanish. -/
lemma cycles_eq_inf_of_isStableFrom :
    Z R p (p + q) = kernelSubobject (K.X.d (p + q) (p + q + 1)) ⊓ F p (p + q) := by
  rw [hZ R p (p + q), hR.eq_bot, Subobject.pullback_bot, inf_comm]

include hD in
/-- **At a stable page the boundaries are the right-hand side of (012T)**,
`Ker(d^n) ∩ F^{p+1}K^n + Im(d^{n-1}) ∩ F^pK^n`: the vanishing `F^{p+R}K^{n+1} = 0` cuts the first
summand `Z_{R-1}^{p+1,q}` down to it, and the exhaustion `F^{p-R+1}K^{n-1} = K^{n-1}` makes the
second the whole image of `d^{n-1}` met with `F^pK^n`. -/
lemma boundaries_eq_sup_of_isStableFrom :
    D R p (p + q) =
      kernelSubobject (K.X.d (p + q) (p + q + 1)) ⊓ F (p + 1) (p + q) ⊔
        imageSubobject (K.X.d (p + q - 1) (p + q)) ⊓ F p (p + q) := by
  rw [hD R p (p + q), hZ (R - 1) (p + 1) (p + q), hZ (R - 1) (p - R + 1) (p + q - 1),
    show p + 1 + (R - 1) = p + R by omega, show p + q - 1 + 1 = p + q by omega,
    show p - R + 1 + (R - 1) = p by omega, hR.eq_bot, hR.eq_top, Subobject.pullback_bot,
    top_inf_eq, Abelian.Subobject.exists_pullback_eq_inf, inf_comm (F (p + 1) (p + q)),
    inf_comm (F p (p + q))]

include hF hD in
/-- The boundaries at a stable page lie in the cycles: both summands of (012T) do. -/
lemma boundaries_le_cycles_of_isStableFrom : D R p (p + q) ≤ Z R p (p + q) := by
  rw [cycles_eq_inf_of_isStableFrom hZ hR, boundaries_eq_sup_of_isStableFrom hZ hD hR]
  exact sup_le (inf_le_inf_left _ (F_antitone K F hF p (p + 1) (p + q) (by omega)))
    (inf_le_inf_right _ (image_le_kernel _ _ (by simp)))

include hF hD in
/-- **`F^{p+1}K^n` meets the cycles inside the boundaries.**  This is the side condition of
`cokernelIsoSup`: it is what lets `F^{p+1}K^n` be adjoined to numerator and denominator of the
stable page without changing the quotient. -/
lemma inf_cycles_le_boundaries_of_isStableFrom :
    F (p + 1) (p + q) ⊓ Z R p (p + q) ≤ D R p (p + q) := by
  rw [cycles_eq_inf_of_isStableFrom hZ hR, boundaries_eq_sup_of_isStableFrom hZ hD hR,
    inf_left_comm, inf_eq_left.mpr (F_antitone K F hF p (p + 1) (p + q) (by omega))]
  exact le_sup_left

/-- **At a stable page the cycles of `Z_R^{p,q}` are cycles of `K^•`**: they are killed by
`d^n`, which is what lets them be lifted to `Z^n(K^•)` and given a cohomology class. -/
lemma arrow_comp_d_eq_zero_of_isStableFrom :
    (Z R p (p + q)).arrow ≫ K.X.d (p + q) (p + q + 1) = 0 :=
  Subobject.arrow_comp_eq_zero_of_le_kernelSubobject
    (le_trans (le_of_eq (cycles_eq_inf_of_isStableFrom hZ hR)) inf_le_left)

/-- The cycles at a stable page lie in the stable cycles of (012S). -/
lemma cycles_le_stableCycles_of_isStableFrom :
    Z R p (p + q) ≤
      kernelSubobject (K.X.d (p + q) (p + q + 1)) ⊓ F p (p + q) ⊔ F (p + 1) (p + q) :=
  le_trans (le_of_eq (cycles_eq_inf_of_isStableFrom hZ hR)) le_sup_left

/-- The numerator of the stable page with `F^{p+1}K^n` adjoined is the stable cycles, the
left-hand side of (012S). -/
lemma sup_cycles_eq_of_isStableFrom :
    Z R p (p + q) ⊔ F (p + 1) (p + q) =
      kernelSubobject (K.X.d (p + q) (p + q + 1)) ⊓ F p (p + q) ⊔ F (p + 1) (p + q) := by
  rw [cycles_eq_inf_of_isStableFrom hZ hR]

include hD in
/-- The denominator of the stable page with `F^{p+1}K^n` adjoined is the stable boundaries, the
left-hand side of (012T), met with the stable cycles. -/
lemma sup_boundaries_eq_of_isStableFrom :
    D R p (p + q) ⊔ F (p + 1) (p + q) =
      (imageSubobject (K.X.d (p + q - 1) (p + q)) ⊓ F p (p + q) ⊔ F (p + 1) (p + q)) ⊓
        (kernelSubobject (K.X.d (p + q) (p + q + 1)) ⊓ F p (p + q) ⊔ F (p + 1) (p + q)) := by
  rw [inf_eq_left.mpr (sup_le_sup_right
      (inf_le_inf_right _ (image_le_kernel _ _ (by simp))) (F (p + 1) (p + q))),
    boundaries_eq_sup_of_isStableFrom hZ hD hR, sup_assoc,
    sup_eq_right.mpr (inf_le_right.trans le_sup_right)]

end StablePage

/-- **`Im(H^n(F^{p+1}K^•) ⟶ H^n(K^•))` is the step `F^{p+1}H^n(K^•)` of the induced
filtration.**  The last link of the convergence chain needs this: the composite
`F^{p+1}K^• ⟶ F^pK^• ⟶ K^•` is the inclusion of `F^{p+1}K^•`. -/
lemma imageSubobject_homologyMap_comp_eq (K : Filtered C) (n p : ℤ) :
    imageSubobject (HomologicalComplex.homologyMap (K.filtration.diagram.map
          (homOfLE (Int.le_add_one le_rfl) : (p : ℤ) ⟶ p + 1).op) n ≫
        HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n) =
      K.inducedFiltrationStep n (p + 1) := by
  rw [← HomologicalComplex.homologyMap_comp, Filtration.diagram_map_comp_ι_app]

/-- **The step `F^{p+1}H^n(K^•)` of the induced filtration lies in the step `F^pH^n(K^•)`.**
`inducedFiltrationStep_antitone` at the single step the graded piece `gr^p` is the quotient over,
named so that the inequality is a declaration rather than an application of `Antitone`: that is
what lets the quotient `gr^pH^n(K^•)` be rewritten in. -/
lemma inducedFiltrationStep_succ_le (K : Filtered C) (n p : ℤ) :
    K.inducedFiltrationStep n (p + 1) ≤ K.inducedFiltrationStep n p :=
  K.inducedFiltrationStep_antitone n (Int.le_add_one le_rfl)

/-- **`gr^pH^n(K^•)` presented by `image.preComp` is the quotient of two steps of the induced
filtration.**  The last link of the convergence chain: `cokernelPreCompIso` presents the graded
piece as a quotient of two image subobjects, and those images *are* the steps `F^{p+1}H^n(K^•)`
and `F^pH^n(K^•)` of [Stacks, Tag 012P]. -/
noncomputable def preCompIsoGrInducedFiltration (K : Filtered C) (n p : ℤ) :
    cokernel (image.preComp
        (HomologicalComplex.homologyMap (K.filtration.diagram.map
          (homOfLE (Int.le_add_one le_rfl) : (p : ℤ) ⟶ p + 1).op) n)
        (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n)) ≅
      cokernel (Subobject.ofLE (K.inducedFiltrationStep n (p + 1))
        (K.inducedFiltrationStep n p) (K.inducedFiltrationStep_succ_le n p)) :=
  cokernelPreCompIso _ _ ≪≫
    cokernelOfLEIso (imageSubobject_comp_le _ _) (K.inducedFiltrationStep_succ_le n p)
      (imageSubobject_homologyMap_comp_eq K n p) rfl

/-- The equation characterising `preCompIsoGrInducedFiltration`. -/
@[reassoc]
lemma π_preCompIsoGrInducedFiltration (K : Filtered C) (n p : ℤ) :
    cokernel.π (image.preComp
          (HomologicalComplex.homologyMap (K.filtration.diagram.map
            (homOfLE (Int.le_add_one le_rfl) : (p : ℤ) ⟶ p + 1).op) n)
          (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n)) ≫
        (preCompIsoGrInducedFiltration K n p).hom =
      (imageSubobjectIso (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n)).inv ≫
        cokernel.π (Subobject.ofLE (K.inducedFiltrationStep n (p + 1))
          (K.inducedFiltrationStep n p) (K.inducedFiltrationStep_succ_le n p)) := by
  rw [preCompIsoGrInducedFiltration, Iso.trans_hom, ← Category.assoc, π_cokernelPreCompIso,
    Category.assoc, π_cokernelOfLEIso]

/-- The inverse of `imageSubobjectIso` followed by the arrow of the step `F^pH^n(K^•)` is the
image inclusion. -/
private lemma imageSubobjectIso_inv_comp_arrow (K : Filtered C) (n p : ℤ) :
    (imageSubobjectIso (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n)).inv ≫
      (K.inducedFiltrationStep n p).arrow =
      image.ι (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n) := by
  simp

/-- **A subobject of `F^pK^n` killed by `d^n` factors through `A = Ker(d^n) ∩ F^pK^n`**, the
source of the two maps of [Stacks, Tag 012Q].  The factorisation is unique, `A` being a
subobject. -/
private lemma exists_factorThru_pullback_iCycles (K : Filtered C) (n p : ℤ)
    (F : ∀ (_p n : ℤ), Subobject (K.X.X n)) (P : Subobject (K.X.X n)) (hPF : P ≤ F p n)
    (t : (P : C) ⟶ K.X.cycles n) (ht : t ≫ K.X.iCycles n = P.arrow) :
    ∃ w : (P : C) ⟶ ((Subobject.pullback (K.X.iCycles n)).obj (F p n) : C),
      w ≫ ((Subobject.pullback (K.X.iCycles n)).obj (F p n)).arrow = t :=
  ⟨Subobject.factorThru _ t ((pullback_factors_iff _ _ _).2
      (by rw [ht]; exact Subobject.factors_of_le _ hPF (Subobject.factors_self P))),
    Subobject.factorThru_arrow _ _ _⟩

/-- **A subobject of `F^pK^n` killed by `d^n` has a cohomology class lying in `F^pH^n(K^•)`.**
The factorisation `t` through the cycles of `K^•` and the resulting map `β` to the step
`F^pH^n(K^•) = Im(H^n(F^pK^•) ⟶ H^n(K^•))` of the induced filtration; both are unique, being
pinned by the monomorphisms `Z^n(K^•) ⟶ K^n` and `F^pH^n(K^•) ⟶ H^n(K^•)`.

This is the pair of maps in terms of which `π_pageIsoGrAt` characterises the convergence
identification, and the reason that characterisation is natural: `t` and `β` are built from
`P.arrow` and `H^n`, both of which a morphism of filtered complexes acts on. -/
lemma exists_liftCycles_toInducedFiltrationStep (K : Filtered C) (n p : ℤ)
    (F : ∀ (_p n : ℤ), Subobject (K.X.X n))
    (hF : ∀ p n : ℤ, F p n = Subobject.mk ((K.filtration.ι.app (op p)).f n))
    (P : Subobject (K.X.X n)) (hPF : P ≤ F p n) (hPd : P.arrow ≫ K.X.d n (n + 1) = 0) :
    ∃ (t : (P : C) ⟶ K.X.cycles n) (β : (P : C) ⟶ (K.inducedFiltrationStep n p : C)),
      t ≫ K.X.iCycles n = P.arrow ∧
        β ≫ (K.inducedFiltrationStep n p).arrow = t ≫ K.X.homologyπ n := by
  obtain ⟨w, hw⟩ :=
    exists_factorThru_pullback_iCycles K n p F P hPF
      (K.X.liftCycles P.arrow (n + 1) (by simp) hPd) (by simp)
  obtain ⟨b, -, hb⟩ := exists_epi_comp_image_ι_homologyMap_filtration K p n F _ hF rfl
  refine ⟨K.X.liftCycles P.arrow (n + 1) (by simp) hPd,
    w ≫ b ≫ (imageSubobjectIso _).inv, by simp, ?_⟩
  rw [Category.assoc, Category.assoc, imageSubobjectIso_inv_comp_arrow, hb, ← Category.assoc, hw]

section Convergence

variable (K : Filtered C) (F : ∀ (_p n : ℤ), Subobject (K.X.X n))
  (hF : ∀ p n : ℤ, F p n = Subobject.mk ((K.filtration.ι.app (op p)).f n))
  (Z : ∀ (_r _p n : ℤ), Subobject (K.X.X n))
  (hZ : ∀ r p n : ℤ, Z r p n =
    F p n ⊓ (Subobject.pullback (K.X.d n (n + 1))).obj (F (p + r) (n + 1)))
  (D : ∀ (_r _p n : ℤ), Subobject (K.X.X n))
  (hD : ∀ r p n : ℤ, D r p n = Z (r - 1) (p + 1) n ⊔
    (Subobject.«exists» (K.X.d (n - 1) n)).obj (Z (r - 1) (p - r + 1) (n - 1)))
  (E : CohomologicalSpectralSequence C 0)
  (hE : ∀ (r p q n : ℤ) (hr : 0 ≤ r) (_ : n = p + q), (E.page r hr).X (p, q) ≅
    cokernel (Subobject.ofLE _ _ (inf_le_right : D r p n ⊓ Z r p n ≤ Z r p n)))

include hE

include hZ

include hD hF

/-- **Degreewise finiteness makes the inclusions (012S) and (012T) equalities.**  The fourth
conclusion of [Stacks, Tag 012W]: the stable cycles are `Ker(d^n) ∩ F^pK^n + F^{p+1}K^n` and the
stable boundaries are `Im(d^{n-1}) ∩ F^pK^n + F^{p+1}K^n`, each presented as the bound of the
family it is the limit of. -/
lemma isGLB_isLUB_stable (hK : K.filtration.IsDegreewiseFinite) (p n : ℤ) :
    IsGLB (Set.range fun r : ℕ =>
        F p n ⊓ (Subobject.pullback (K.X.d n (n + 1))).obj (F (p + r) (n + 1)) ⊔ F (p + 1) n)
      (kernelSubobject (K.X.d n (n + 1)) ⊓ F p n ⊔ F (p + 1) n) ∧
    IsLUB (Set.range fun r : ℕ =>
        F p n ⊓ (Subobject.«exists» (K.X.d (n - 1) n)).obj (F (p - r) (n - 1)) ⊔ F (p + 1) n)
      (imageSubobject (K.X.d (n - 1) n) ⊓ F p n ⊔ F (p + 1) n) :=
  (isBounded_and_converges_of_isDegreewiseFinite K hK F hF Z hZ D hD
    (fun m p' => K.inducedFiltrationStep m p') (fun _ _ => rfl) E hE).2.2.2.1 p n

/-- **`E_R^{p,q} ≅ gr^pH^{p+q}(K^•)` at a supplied stable page `R`.**  The seven-link chain of
`nonempty_pageInfinityIso_gr'`, as data and with the page `R` an argument instead of a choice:
the page identification `hE`, the two equality transports putting the page in the shape of (012S)
and (012T), the adjunction of `F^{p+1}K^n` to numerator and denominator (`cokernelIsoSup`), the
comparison of [Stacks, Tag 012V] (`CochainComplex.stablePageIsoGradedPiece`), and the two links
turning `Limits.image.preComp` into the quotient of two steps of the induced filtration.

Supplying `R` is what makes the identification comparable at two filtered complexes: a stable page
chosen separately at each of them is no common page, and
`CategoryTheory.SpectralSequence.Hom.mapPageInfinity_eq` needs one.  By `IsStableFrom.mono` a
common stable page always exists, so nothing is lost. -/
noncomputable def pageIsoGrAt (hK : K.filtration.IsDegreewiseFinite) (p q R : ℤ)
    (hR : IsStableFrom K F p q R) :
    (E.page R hR.zero_le).X (p, q) ≅
      cokernel (Subobject.ofLE (K.inducedFiltrationStep (p + q) (p + 1))
        (K.inducedFiltrationStep (p + q) p)
        (K.inducedFiltrationStep_succ_le (p + q) p)) :=
  hE R p q (p + q) hR.zero_le rfl ≪≫
    cokernelOfLEIso inf_le_right (boundaries_le_cycles_of_isStableFrom hF hZ hD hR)
      (inf_eq_left.mpr (boundaries_le_cycles_of_isStableFrom hF hZ hD hR)) rfl ≪≫
    cokernelIsoSup (D R p (p + q)) (Z R p (p + q)) (F (p + 1) (p + q))
      (boundaries_le_cycles_of_isStableFrom hF hZ hD hR)
      (inf_cycles_le_boundaries_of_isStableFrom hF hZ hD hR) ≪≫
    cokernelOfLEIso (sup_le_sup_right (boundaries_le_cycles_of_isStableFrom hF hZ hD hR) _)
      inf_le_right (sup_boundaries_eq_of_isStableFrom hZ hD hR)
      (sup_cycles_eq_of_isStableFrom hZ hR) ≪≫
    stablePageIsoGradedPiece K p (p + q) F _ _ _ hF rfl
      (isGLB_isLUB_stable K F hF Z hZ D hD E hE hK p (p + q)).1
      (isGLB_isLUB_stable K F hF Z hZ D hD E hE hK p (p + q)).2 rfl rfl _
      (stableCyclesLift_comp_arrow K p (p + q) F _ _ rfl
        (isGLB_isLUB_stable K F hF Z hZ D hD E hE hK p (p + q)).1)
      _ (toImageHomologyMap_comp_image_ι K p (p + q) F _ hF rfl) ≪≫
    preCompIsoGrInducedFiltration K (p + q) p

/-- **The equation characterising `pageIsoGrAt`.**  The class in `E_R^{p,q}` of a cycle of `K^•`
lying in `F^pK^n` -- that is, of an element of `Z_R^{p,q} = Ker(d^n) ∩ F^pK^n` -- goes to the class
in `gr^pH^n(K^•)` of its cohomology class.

`t` is the factorisation through the cycles of `K^•` and `β` the resulting map to `F^pH^n(K^•)`,
both supplied by `exists_liftCycles_toInducedFiltrationStep` and both unique, being pinned by
monomorphisms; so this equation determines `pageIsoGrAt` completely, the projection out of
`Z_R^{p,q}` being an epimorphism.

This is the whole content of the seven-link chain as far as naturality is concerned.  Both sides
are written in terms of `K^n`, `Z^n(K^•)` and `H^n(K^•)` only -- no stable cycles `Z_∞^{p,q}`, no
quotient of a `Subobject.ofLE` -- and a morphism of filtered complexes acts on each of those. -/
lemma π_pageIsoGrAt (hK : K.filtration.IsDegreewiseFinite) (p q R : ℤ)
    (hR : IsStableFrom K F p q R)
    (t : ((Z R p (p + q) : Subobject (K.X.X (p + q))) : C) ⟶ K.X.cycles (p + q))
    (ht : t ≫ K.X.iCycles (p + q) = (Z R p (p + q)).arrow)
    (β : ((Z R p (p + q) : Subobject (K.X.X (p + q))) : C) ⟶
      (K.inducedFiltrationStep (p + q) p : C))
    (hβ : β ≫ (K.inducedFiltrationStep (p + q) p).arrow = t ≫ K.X.homologyπ (p + q)) :
    cokernel.π (Subobject.ofLE _ _
          (inf_le_right : D R p (p + q) ⊓ Z R p (p + q) ≤ Z R p (p + q))) ≫
        (hE R p q (p + q) hR.zero_le rfl).inv ≫
          (pageIsoGrAt K F hF Z hZ D hD E hE hK p q R hR).hom =
      β ≫ cokernel.π (Subobject.ofLE (K.inducedFiltrationStep (p + q) (p + 1))
        (K.inducedFiltrationStep (p + q) p)
        (K.inducedFiltrationStep_succ_le (p + q) p)) := by
  obtain ⟨w, hw⟩ := exists_factorThru_pullback_iCycles K (p + q) p F (Z R p (p + q))
    (by rw [cycles_eq_inf_of_isStableFrom hZ hR]; exact inf_le_right) t ht
  have hGLB := (isGLB_isLUB_stable K F hF Z hZ D hD E hE hK p (p + q)).1
  have hLUB := (isGLB_isLUB_stable K F hF Z hZ D hD E hE hK p (p + q)).2
  -- the generator of the stable page comes from `A = Ker(d^n) ∩ F^pK^n`
  have hgen : Subobject.ofLE (Z R p (p + q))
        (kernelSubobject (K.X.d (p + q) (p + q + 1)) ⊓ F p (p + q) ⊔ F (p + 1) (p + q))
        (cycles_le_stableCycles_of_isStableFrom hZ hR) =
      w ≫ stableCyclesLift K p (p + q) F _ _ rfl hGLB :=
    (cancel_mono _).1 (by
      rw [Subobject.ofLE_arrow, Category.assoc, stableCyclesLift_comp_arrow, ← Category.assoc,
        hw, ht])
  -- and `β` is the cohomology class of that generator
  have hcls : w ≫ toImageHomologyMap K p (p + q) F _ hF rfl ≫
        (imageSubobjectIso (HomologicalComplex.homologyMap
          (K.filtration.ι.app (op p)) (p + q))).inv = β :=
    (cancel_mono (K.inducedFiltrationStep (p + q) p).arrow).1 (by
      rw [hβ, Category.assoc, Category.assoc, imageSubobjectIso_inv_comp_arrow,
        toImageHomologyMap_comp_image_ι, ← Category.assoc, hw])
  -- the middle transport, crossed by the generator on either side
  have hmid := comp_π_cokernelOfLEIso
      (sup_le_sup_right (boundaries_le_cycles_of_isStableFrom hF hZ hD hR) (F (p + 1) (p + q)))
      (inf_le_right :
        (imageSubobject (K.X.d (p + q - 1) (p + q)) ⊓ F p (p + q) ⊔ F (p + 1) (p + q)) ⊓
            (kernelSubobject (K.X.d (p + q) (p + q + 1)) ⊓ F p (p + q) ⊔ F (p + 1) (p + q)) ≤
          kernelSubobject (K.X.d (p + q) (p + q + 1)) ⊓ F p (p + q) ⊔ F (p + 1) (p + q))
      (sup_boundaries_eq_of_isStableFrom hZ hD hR) (sup_cycles_eq_of_isStableFrom hZ hR)
      (Subobject.ofLE (Z R p (p + q)) (Z R p (p + q) ⊔ F (p + 1) (p + q)) le_sup_left)
      (Subobject.ofLE (Z R p (p + q))
        (kernelSubobject (K.X.d (p + q) (p + q + 1)) ⊓ F p (p + q) ⊔ F (p + 1) (p + q))
        (cycles_le_stableCycles_of_isStableFrom hZ hR))
      (by rw [Subobject.ofLE_arrow, Subobject.ofLE_arrow])
  simp only [pageIsoGrAt, Iso.trans_hom, Iso.inv_hom_id_assoc]
  rw [π_cokernelOfLEIso_assoc, π_cokernelIsoSup_assoc, reassoc_of% hmid, hgen, Category.assoc,
    reassoc_of% (stablePageIsoGradedPiece_spec K p (p + q) F _ _ _ hF rfl hGLB hLUB rfl rfl _
      (stableCyclesLift_comp_arrow K p (p + q) F _ _ rfl hGLB) _
      (toImageHomologyMap_comp_image_ι K p (p + q) F _ hF rfl)),
    ← hcls, Category.assoc, Category.assoc]
  exact congrArg (fun u => w ≫ toImageHomologyMap K p (p + q) F
      ((Subobject.pullback (K.X.iCycles (p + q))).obj (F p (p + q))) hF rfl ≫ u)
    (π_preCompIsoGrInducedFiltration K (p + q) p)

end Convergence

/-! ### Naturality of the convergence identification

The two obstructions to naturality that the implementation notes above record are both removed at
this specialisation.  The page identification `hE`, an unconstrained family of isomorphisms at the
generality of `nonempty_pageInfinityIso_gr'`, is here `FilteredComplexSpectralSequence.eIso`, whose
components are identities, so every square through it commutes; and the stable page is supplied
rather than chosen, so one page can serve two filtered complexes at once (`IsStableFrom.mono`
produces it as a maximum).

Naturality does *not* need the functoriality of the subobject bookkeeping those notes also ask for
-- no morphism `Z_∞^{p,q}(K) ⟶ Z_∞^{p,q}(L)`, and none of the commuting squares of quotients of
`Subobject.ofLE`.  The reason is `π_pageIsoGrAt`: the chain is pinned by an equation both of whose
sides live on `Z_R^{p,q}`, `Z^n(K^•)` and `H^n(K^•)` only.  Cancelling the epimorphism
`cokernel.π` on the source and the monomorphism `F^pH^n(L^•) ⟶ H^n(L^•)` on the target reduces the
naturality square to the commuting square of `φ` over `K^n ⟶ L^n`, where the identity holds for the
reason it always does.

The spectral sequence is named here as `CochainComplex.filteredSpectralSequence K` and the induced
morphism as `CochainComplex.filteredSpectralSequenceMap φ`, which are
`CochainComplex.Filtered.spectralSequenceFunctor.obj K` and `.map φ` -- by
`CochainComplex.Filtered.spectralSequenceFunctor_obj` and
`CochainComplex.Filtered.spectralSequenceFunctor_map`, both `rfl`.  The point of the choice is
transparency: through `filteredSpectralSequence` the page object `E_R^{p,q}` unfolds to the
subquotient `Z_R^{p,q}/(D_R^{p,q} ⊓ Z_R^{p,q})` by reducible definitions only, which is what lets
the subquotient-level facts (`FilteredComplexSpectralSequence.π_pageObjMap`) be rewritten into a
statement about the page. -/

/-- **`E_R^{p,q} ≅ gr^pH^{p+q}(K^•)` for the canonical spectral sequence, at a supplied stable
page.**  `pageIsoGrAt` for `CochainComplex.filteredSpectralSequence`, whose page identification
`FilteredComplexSpectralSequence.eIso` is an identity. -/
noncomputable def canonicalPageIsoGr (K : Filtered C)
    (hK : K.filtration.IsDegreewiseFinite) (p q R : ℤ)
    (hR : IsStableFrom K (filtrationSubobject K) p q R) :
    ((filteredSpectralSequence K).page R hR.zero_le).X (p, q) ≅
      cokernel (Subobject.ofLE (K.inducedFiltrationStep (p + q) (p + 1))
        (K.inducedFiltrationStep (p + q) p) (K.inducedFiltrationStep_succ_le (p + q) p)) :=
  pageIsoGrAt K (filtrationSubobject K) (fun _ _ => rfl)
    (cycles K.X (filtrationSubobject K)) (fun _ _ _ => rfl)
    (boundaries K.X (filtrationSubobject K)) (fun _ _ _ => rfl) _
    (eIso K.X (filtrationSubobject K) (filtrationSubobject_antitone K)) hK p q R hR

/-- **The equation characterising `canonicalPageIsoGr`.**  `π_pageIsoGrAt` with the page
identification cancelled: the class of a cycle of `K^•` lying in `F^pK^n` goes to the class in
`gr^pH^n(K^•)` of its cohomology class. -/
@[reassoc]
lemma π_canonicalPageIsoGr (K : Filtered C)
    (hK : K.filtration.IsDegreewiseFinite) (p q R : ℤ)
    (hR : IsStableFrom K (filtrationSubobject K) p q R)
    (t : ((cycles K.X (filtrationSubobject K) R p (p + q) : Subobject (K.X.X (p + q))) : C) ⟶
      K.X.cycles (p + q))
    (ht : t ≫ K.X.iCycles (p + q) = (cycles K.X (filtrationSubobject K) R p (p + q)).arrow)
    (β : ((cycles K.X (filtrationSubobject K) R p (p + q) : Subobject (K.X.X (p + q))) : C) ⟶
      (K.inducedFiltrationStep (p + q) p : C))
    (hβ : β ≫ (K.inducedFiltrationStep (p + q) p).arrow = t ≫ K.X.homologyπ (p + q)) :
    cokernel.π (den K.X (filtrationSubobject K) R p (p + q)) ≫
        (canonicalPageIsoGr K hK p q R hR).hom =
      β ≫ cokernel.π (Subobject.ofLE (K.inducedFiltrationStep (p + q) (p + 1))
        (K.inducedFiltrationStep (p + q) p) (K.inducedFiltrationStep_succ_le (p + q) p)) := by
  simpa [canonicalPageIsoGr] using
    π_pageIsoGrAt K (filtrationSubobject K) (fun _ _ => rfl)
      (cycles K.X (filtrationSubobject K)) (fun _ _ _ => rfl)
      (boundaries K.X (filtrationSubobject K)) (fun _ _ _ => rfl) _
      (eIso K.X (filtrationSubobject K) (filtrationSubobject_antitone K)) hK p q R hR t ht β hβ

end CochainComplex.Filtered

end
