module

public import BCHM.Cone
public import BCHM.Resolution
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Base point freeness and connectedness

Sections 20 and 21.2–3. To handle nonnormal supports, and also the actual
scheme fibres in the Cascini–Tanaka theorem, line bundles are given by
transition units. Generation on their inverse images uses sections on the
scheme itself. Birational pullbacks of weights continue to use Main's divisors.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
variable {k : Type u} [Field k] {X Y Z U V W : Variety k}
variable {S T B : Scheme.{u}}

/-- Line bundle on a scheme, including reducible or nonreduced schemes. -/
structure Line (S : Scheme.{u}) where
  I : Type u
  V : I → S.Opens
  cover : iSup V = ⊤
  u : ∀ i j, Γ(S, V i ⊓ V j)ˣ
  cocycle : ∀ i j x, ∀ h : x ∈ V i ⊓ V j, ∀ l, ∀ hl : x ∈ V l,
    S.presheaf.germ _ x h (u i j).val *
    S.presheaf.germ (V j ⊓ V l) x ⟨h.2, hl⟩ (u j l).val =
    S.presheaf.germ (V i ⊓ V l) x ⟨h.1, hl⟩ (u i l).val

/-- Generation of the nth tensor power pulled back to T on the indicated open.
The local coefficients are required to agree as germs, including nilpotents. -/
def Generates (L : Line S) (g : T ⟶ S) (n : ℕ) (O : T.Opens) : Prop :=
  ∀ x : T, x ∈ O →
    ∃ s : ∀ i, Γ(T, O ⊓ (g ⁻¹ᵁ L.V i)),
      (∀ i j y, ∀ hy : y ∈ O, ∀ hi : g y ∈ L.V i, ∀ hj : g y ∈ L.V j,
        T.presheaf.germ (O ⊓ (g ⁻¹ᵁ L.V i)) y ⟨hy, hi⟩ (s i) =
        g.stalkMap y (S.presheaf.germ (L.V i ⊓ L.V j) (g y) ⟨hi, hj⟩ (L.u i j).val)^n *
        T.presheaf.germ (O ⊓ (g ⁻¹ᵁ L.V j)) y ⟨hy, hj⟩ (s j)) ∧
      ∃ i, ∃ h : x ∈ O ⊓ (g ⁻¹ᵁ L.V i), IsUnit (T.presheaf.germ _ x h (s i))

def SemiPull (π : S ⟶ B) (L : Line S) (g : T ⟶ S) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ O : B.affineOpens, Generates L g n ((g ≫ π) ⁻¹ᵁ O.1)

def Fibrewise (π : S ⟶ B) (L : Line S) (y : B) : Prop :=
  ∃ n : ℕ, 0 < n ∧ Generates L (π.fiberι y) n ⊤

def ConnectedOver (π : S ⟶ B) (Z : Set S) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (CommRingCat.of K) ⟶ B),
    _root_.IsPreconnected ((pullback.fst π g) ⁻¹' Z)

def Presents (L : Line X.S) (D : Divisor X) : Prop :=
  ∃ f : L.I → X.F, (∀ i, EquationOn D (L.V i) (f i)) ∧
    ∀ i j, ∀ [Nonempty ((L.V i ⊓ L.V j) : X.S.Opens)],
      X.S.germToFunctionField _ (L.u i j).val = f i / f j

def SemiOn (π : X.S ⟶ U.S) (P : Divisor X) (Z : Set X.S) : Prop :=
  ∃ (m : ℕ) (L : Line X.S) (T : Scheme.{u}) (i : T ⟶ X.S),
    0 < m ∧ Presents L (m • P) ∧ IsClosedImmersion i ∧ IsReduced T ∧
    Set.range (⇑i) = Z ∧ SemiPull π L i

def QLin (D G : Divisor X) : Prop := ∃ m : ℕ, 0 < m ∧ LinEq (m • D) (m • G)

def QRel (π : X.S ⟶ U.S) (D G : Divisor X) : Prop :=
  ∃ (m : ℕ) (E : Divisor X), 0 < m ∧ BaseTwist π E ∧ LinEq (m • D) (m • G + E)

def QPull (π : X.S ⟶ U.S) (D : Divisor X) (P : Divisor U) : Prop :=
  ∃ (m : ℕ) (G : Divisor X), 0 < m ∧ RestrictsCartier π (m • P) G ∧ LinEq (m • D) G

/-! ### Cascini–Tanaka's descent and fibrewise theorems -/

/-- Triviality on the generic fibre after a positive integral multiple, tested
at the horizontal prime divisors of the total space. -/
def GenericTrivial (π : X.S ⟶ U.S) (D : Divisor X) : Prop :=
  ∃ (m : ℕ) (f : X.F), 0 < m ∧ f ≠ 0 ∧
    ∀ P : Prime X, π P.val = genericPoint U.S → (m : ℝ)*D P = (ord P f : ℝ)

/-! ### Relative base point freeness -/

def Floor (D : Divisor X) : Divisor X :=
  D.mapRange (fun x => if x = 1 then 1 else 0) (by simp)

def HasAmplePart (π : X.S ⟶ U.S) (B : Divisor X) : Prop :=
  ∃ A : Divisor X, QCartier A ∧ Ample π A ∧ 0 ≤ A ∧ A ≤ B - Floor B

def Margin (π : X.S ⟶ U.S) (K B L : Divisor X) : Prop :=
  KltPair K B ∧ QCartier L ∧ Nef π L ∧
    ∃ a : ℝ, 0 < a ∧ Nef π (a • L - (K+B)) ∧ Big π (a • L - (K+B))

def ReducedSetting (π : X.S ⟶ U.S) (K B L : Divisor X) : Prop :=
  IsAffine U.S ∧ Contraction π ∧ QFactorial X ∧ KltPair K B ∧
  RationalDiv B ∧ QCartier L ∧ Nef π L ∧ Ample π (L - (K+B))

def Descent (π : X.S ⟶ U.S) (L : Divisor X) : Prop :=
  Contraction π → NumEq π L 0 → ∃ P : Divisor U, QCartier P ∧ QPull π L P

def Stein (π : X.S ⟶ U.S) (M : Divisor X) (g : X.S ⟶ Y.S) : Prop :=
  Contraction g ∧ ∃ (h : Y.S ⟶ U.S) (P : Divisor Y), ProjectiveOver h ∧
    g ≫ h = π ∧ QCartier P ∧ Ample h P ∧ QPull g M P

variable {π : X.S ⟶ U.S} {K Δ L : Divisor X}

/-! ### A flat quotient and estimates at one fibre -/

def PointBase (U : Variety k) : Prop := topologicalKrullDim U.S = 0

def PositiveAt (P : Divisor Y) (z : Y.S) : Prop :=
  ∀ C : Curve Y, z ∈ Set.range (⇑C.f) → 0 < degree C P

def Regular (Y : Variety k) : Prop :=
  ∀ y : Y.S, IsRegularLocalRing (Y.S.presheaf.stalk y)

/-- A compact model of the nef reduction over a point. The chosen closed
point lies in the flat open and every curve through it has positive degree. -/
structure Quotient (π : X.S ⟶ U.S) (L : Divisor X) where
  point : PointBase U
  Y : Variety k
  v : Y.S ⟶ U.S
  projective : ProjectiveOver v
  smooth : Regular Y
  P : Divisor Y
  index : QCartier P
  nef : Nef v P
  W : Variety k
  normal : IsNormal W.S
  a : Modification W X
  b : W.S ⟶ Y.S
  contraction : Contraction b
  comm : a.f ≫ π = b ≫ v
  desc : ∃ D : Divisor W, PullsTo a L D ∧ QPull b D P
  z : Y.S
  closed : IsClosed ({z} : Set Y.S)
  pos : PositiveAt P z
  O : Y.S.Opens
  V : X.S.Opens
  affine : IsAffineOpen O
  contains : z ∈ O
  flat : Flat (b ∣_ O)
  openGraph : IsIso (a.f ∣_ V) ∧ a.f ⁻¹ᵁ V = b ⁻¹ᵁ O
  I : X.S.IdealSheafData
  support : (I.support : Set X.S) ⊆ V
  fibre : I.comap a.f = (Scheme.IdealSheafData.vanishingIdeal ⟨{z},closed⟩).comap b

def PointIdeal (R : Quotient π L) : R.Y.S.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨{R.z}, R.closed⟩

/-- The ideal is the ideal of an effective Cartier divisor in the given frame. -/
def IdealDivisor (I : X.S.IdealSheafData) (E : Divisor X) : Prop :=
  ∀ x : X.S, ∃ (A : X.S.affineOpens) (h : x ∈ A.1) (t : Γ(X.S,A.1)),
    I.ideal A = Ideal.span {t} ∧
    EquationOn E A.1 (algebraMap (X.S.presheaf.stalk x) X.S.functionField
      (X.S.presheaf.germ A.1 x h t))

/-- Local Cartier frame for q*D minus c times the exceptional divisor. Use
the actual ideal generator, even on a potentially nonnormal blowup. -/
def JetFrame (q : Modification Z X) (I : X.S.IdealSheafData)
    (D : Divisor X) (c : ℕ) (z : Z.S) (f : Z.F) : Prop :=
  ∃ (a : X.F) (A : Z.S.affineOpens) (hz : z ∈ A.1) (t : Γ(Z.S,A.1)),
    LocalEquation D (q.f z) a ∧ t ≠ 0 ∧ (I.comap q.f).ideal A = Ideal.span {t} ∧
    f = q.pull a / (algebraMap (Z.S.presheaf.stalk z) Z.S.functionField
      (Z.S.presheaf.germ A.1 z hz t))^c

def JetAmple (q : Modification Z X) (I : X.S.IdealSheafData)
    (D : Divisor X) (c : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ Cartier (m • D) ∧
    ∀ y : Z.S, ∃ (n : ℕ) (s : Z.F) (O : Z.S.Opens),
      0 < n ∧ y ∈ O ∧ IsAffineOpen O ∧
      ∀ x : Z.S, ∃ (f : Z.F) (b : Z.S.presheaf.stalk x),
        JetFrame q I (m • D) (m*c) x f ∧
        algebraMap (Z.S.presheaf.stalk x) Z.S.functionField b = s*f^n ∧
        (x ∈ O ↔ IsUnit b)

def BaseJets (R : Quotient π L) (H : Divisor R.Y) : Prop :=
  ∀ (c δ : ℚ), 0 < c → 0 < δ →
    ∀ (Z : Variety k) (g : Modification Z R.Y), BlowupOf (PointIdeal R) g.f →
      ∀ (E P' H' : Divisor Z), IdealDivisor ((PointIdeal R).comap g.f) E →
        PullsTo g R.P P' → PullsTo g H H' →
        ∃ n₀ : ℕ, ∀ n ≥ n₀, Nef (g.f ≫ R.v) (n • P' + (δ : ℝ) • H' - (c : ℝ) • E)

def SourceJets (R : Quotient π L) : Prop :=
  ∀ A : Divisor X, AmpleCartier π A → ∀ c : ℕ, 0 < c →
    ∀ (Z : Variety k) (q : Modification Z X), BlowupOf R.I q.f →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, JetAmple q R.I (A + n • L) c

/-- The crepant boundary has a single place of log discrepancy zero, measured
as a valuation in the old function field. -/
def OnlyPlace (K B : Divisor X) (v : Place X) : Prop :=
  LC K B ∧ LogDiscrepancy v.a K B v.E 0 ∧
    ∀ w : Place X, LogDiscrepancy w.a K B w.E 0 → ∀ f : X.F, v.value f = w.value f

/-- The projective model after replacing the fibre. The two projections of
the common graph change nothing off the two special loci. The pullback weight
is unchanged. The new klt adjoint records the extracted divisor. -/
structure Replacement (R : Quotient π L) where
  T : Variety k
  v : T.S ⟶ U.S
  projective : ProjectiveOver v
  W : Variety k
  normal : IsNormal W.S
  a : Modification W R.W
  b : Modification W T
  comm : a.f ≫ R.b ≫ R.v = b.f ≫ v
  L' : Divisor T
  index : QCartier L'
  nef : Nef v L'
  same : ∃ (M : Divisor R.W) (H : Divisor W),
    PullsTo R.a L M ∧ PullsTo a M H ∧ PullsTo b L' H
  S : Divisor T
  effective : 0 ≤ S
  rational : QCartier S
  fibre : b.f ⁻¹' support S = (a.f ≫ R.b) ⁻¹' {R.z}
  outside : ∃ (O : Variety k) (i : O.S ⟶ X.S) (j : O.S ⟶ T.S),
    IsOpenImmersion i ∧ IsOpenImmersion j ∧ i ≫ X.toSpec = O.toSpec ∧
    j ≫ T.toSpec = O.toSpec ∧ Set.range (⇑i) = (R.I.support : Set X.S)ᶜ ∧
    Set.range (⇑j) = (support S)ᶜ ∧
    ∀ (w : W.S) (x : O.S), R.a.f (a.f w) = i x → b.f w = j x
  K' : Divisor T
  B' : Divisor T
  klt : KltPair K' B'
  m : ℕ
  adjoint : QLin (K'+B') ((m+1) • L' - (1/2 : ℝ) • S)
  nonnegative : ∀ C : Curve T, degree C L' = 0 → 0 ≤ degree C (K'+B')

/-! ### Connectedness and gluing -/

def SplitSupport (π : X.S ⟶ U.S) (F G : Set X.S) : Prop :=
  IsClosed F ∧ IsClosed G ∧ Disjoint F G ∧ (π '' F ∩ π '' G).Nonempty

def NonKltSet (D : Divisor X) : Set X.S := ⋃ E : Prime X, ⋃ (_ : 1 ≤ D E), E.locus

def Resolves (a : Modification W X) (B : Divisor X) : Prop :=
  IsNormal W.S ∧ ∃ Z : Closeds W.S, (a.f ⁻¹' support B) ⊆ (Z : Set W.S) ∧
    (∀ E, Exceptional a E → E.locus ⊆ (Z : Set W.S)) ∧
    (∀ w, ¬ IsoAt a.f (a.f w) → w ∈ Z) ∧ ∀ w, StrictAt W.S Z w

end BCHM.BPF
end
end
