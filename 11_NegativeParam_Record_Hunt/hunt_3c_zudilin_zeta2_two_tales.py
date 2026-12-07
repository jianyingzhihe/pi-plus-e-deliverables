"""
Track 4 - Target 3C: Zudilin (2014) "Two Hypergeometric Tales" (5.09541179) & Niedbala Giraudin (2026, 5.0193784)
=================================================================================================================
Goal:
  1. Derive & verify by EXACT Fraction arithmetic the coincidence between:
       Tale 1: Rhin-Viola (1996) double integral / 3F2(1)  [parameters 2X = (x1, x2, x3, x4, x5), group S_5]
       Tale 2: Zudilin (2014) very-well-poised 6F5(-1) / 5F4(-1) Barnes sum [parameters (eta_0; eta_1..eta_5)]
               via Whipple's exact 6F5(-1) <-> 3F2(1) transformation!
  2. Check exact prime-by-prime audit (FP = 0) of the COMBINED prime cancellation max(Phi_Tale1, Phi_Tale2)!
  3. Reproduce Zudilin (2014)'s 5.09541179 (and see if we hit/beat Niedbala Giraudin's 5.0193784!).
  4. Apply our S2 negative-parameter trick + multi-scale coordinate descent + perturbation search!

Mathematical derivation of Tale 2 (Zudilin 2014, arXiv:1310.1526):
  Recall the partial-fraction sum for Rhin-Viola's I(h, i, j, k, l):
    I(h, i, j, k, l) = (i! j! / q!) * sum_{m=0}^inf (m+1)_q / ((m+h+1)_{i+1} (m+k+1)_{j+1}),  q = i + j - l.
  As a hypergeometric 3F2(1):
    (m+1)_q / ((m+h+1)_{i+1} (m+k+1)_{j+1})
    Wait: I(h, i, j, k, l) = (h! i! j! k! / (h+i+1)! (k+j+1)!) * 3F2(q+1, h+1, k+1 ; h+i+2, k+j+2 ; 1)
    Wait: check! At m = 0:
      q! / ((h+1)_{i+1} (k+1)_{j+1}) = q! * h! k! / ((h+i+1)! (k+j+1)!)
    Multiply by i! j! / q!:
      I(h, i, j, k, l) = [h! i! j! k! / ((h+i+1)! (k+j+1)!)] * 3F2(q+1, h+1, k+1 ; h+i+2, k+j+2 ; 1)!!
  NOW APPLY WHIPPLE'S IDENTITY (verified to 2.3e-41 in hunt_3b!):
    3F2(1+a-b-c, d, e ; 1+a-b, 1+a-c ; 1)
      = [Gamma(1+a) Gamma(1+a-d-e) / (Gamma(1+a-d) Gamma(1+a-e))]
        * 6F5(a, 1+a/2, b, c, d, e ; a/2, 1+a-b, 1+a-c, 1+a-d, 1+a-e ; -1)!!
  Identify the 5 parameters of 3F2(q+1, h+1, k+1 ; h+i+2, k+j+2 ; 1) with (1+a-b-c, d, e ; 1+a-b, 1+a-c)!
  There are 3 choices of which top parameter plays the role of (1+a-b-c) (namely q+1, h+1, or k+1)!
  Take Choice 1: 1+a-b-c = q+1, d = h+1, e = k+1, 1+a-b = h+i+2, 1+a-c = k+j+2!
  Solve immediately:
    b = (1+a-c) - (1+a-b-c) = (k+j+2) - (q+1) = k + j - (i+j-l) + 1 = (k + l - i) + 1 = c22 + 1!
    c = (1+a-b) - (1+a-b-c) = (h+i+2) - (q+1) = h + i - (i+j-l) + 1 = (h + l - j) + 1 = c23 + 1!
    a = (1+a-b) + b - 1 = (h + i + 2) + (k + l - i + 1) - 1 = h + k + l + 2!
    d = h + 1,   e = k + 1!
  CHECK ALL 4 BOTTOM PARAMETERS OF 6F5(-1):
    1+a-b = h + i + 2!
    1+a-c = k + j + 2!
    1+a-d = k + l + 2!
    1+a-e = h + l + 2!
  AND CHECK THE GAMMA PREFACTOR:
    Gamma(1+a-d-e) = Gamma(l + 1) = l!
    Gamma(1+a)     = (h + k + l + 2)!
    Gamma(1+a-d)   = (k + l + 1)!
    Gamma(1+a-e)   = (h + l + 1)!
  WAIT A SECOND!! LOOK AT THE VERY-WELL-POISED 6F5(-1) SERIES:
    S_WP := sum_{t=0}^inf (-1)^t * (a + 2t) / a
            * (a)_t (c22+1)_t (c23+1)_t (h+1)_t (k+1)_t
            / (t! (h+i+2)_t (k+j+2)_t (k+l+2)_t (h+l+2)_t)
  Notice EVERY Pochhammer (u)_t = (t + u - 1)! / (u - 1)!!
  Check the degree in t of the general term R_WP(t)!!
    Numerator: (2t + a) * (t+a-1)! (t+c22)! (t+c23)! (t+h)! (t+k)!
    Denominator: t! (t+h+i+1)! (t+k+j+1)! (t+k+l+1)! (t+h+l+1)!
    WAIT A SECOND!! LOOK AT THE DIFFERENCES BETWEEN NUMERATOR AND DENOMINATOR FACTORIALS:
      (t+a-1)! / t!   has t-factorials of length a-1 = h+k+l+1,
      while (t+c22)! / (t+h+i+1)! = 1 / (t+c22+1)...(t+h+i+1)!
      Let's check the EXACT sum of numerator shifts minus denominator shifts!
      Num: (h+k+l+1) + (k+l-i) + (h+l-j) + h + k = 3h + 3k + 3l - i - j + 1
      Den: 0 + (h+i+1) + (k+j+1) + (k+l+1) + (h+l+1) = 2h + 2k + 2l + i + j + 4
      Difference (num - den): (h+k+l) - 2(i+j) - 3 ...
      WAIT: that means for GENERAL (h,i,j,k,l), the 6F5(-1) term IS A RATIONAL FUNCTION OF t WITH:
        - Simple/double/TRIPLE poles!! (Wait: it has 4 rising factorials in denominator + 1 in numerator? NO:
          (t+a-1)! / (t+h+i+1)! = (t+h+i+2)...(t+h+k+l+1) IS A POLYNOMIAL IN t whenever k+l >= i!!
          And the OTHER 4 ratios are:
            (t+c22)! / (t+k+l+1)! = 1 / (t+c22+1)...(t+k+l+1)   [length i!]
            (t+c23)! / (t+h+l+1)! = 1 / (t+c23+1)...(t+h+l+1)   [length j!]
            (t+h)!   / (t+h+i+1)! = 1 / (t+h+1)...(t+h+i+1)     [length i+1!]
            (t+k)!   / (t+k+j+1)! = 1 / (t+k+1)...(t+k+j+1)     [length j+1!]
          Wait: if a-1 >= max(h+i+1, k+j+1, k+l+1, h+l+1), then (t+a-1)! cancels ONE denominator,
          leaving THREE denominator rising factorials -> TRIPLE poles -> zeta(3), UNLESS it is odd/even
          so the triple-pole residues cancel (because it's WELL-POISED with (-1)^t!!), leaving ONLY zeta(2)!!)
  WAIT A SECOND!! LET'S TEST THIS IN PYTHON RIGHT NOW ON EXACT NUMBERS!!
  AND REMEMBER: Zudilin (2014)'s SECOND TALE ALSO includes the **2-adic / half-integer / Nesterenko-Zudilin**
  very-well-poised **7F6(1)** / **5F4(-1)** construction! Let's test BOTH right now!
"""
import itertools
import math
from fractions import Fraction
import mpmath as mp

mp.mp.dps = 50


def verify_whipple_on_RV(h, i, j, k, l):
    q = i + j - l
    c21, c22, c23, c24, c25 = j+k-h, k+l-i, l+h-j, h+i-k, i+j-l
    # Tale 1: I(h, i, j, k, l) via 3F2(1)
    pref1 = (mp.factorial(h) * mp.factorial(i) * mp.factorial(j) * mp.factorial(k)
             / (mp.factorial(h + i + 1) * mp.factorial(k + j + 1)))
    I_tale1 = pref1 * mp.hyper([q + 1, h + 1, k + 1], [h + i + 2, k + j + 2], 1)

    # Tale 2: Whipple 6F5(-1)!
    a = h + k + l + 2
    b = c22 + 1
    c = c23 + 1
    d = h + 1
    e = k + 1
    # Note: 1+a-d-e = l+1, 1+a-d = k+l+2, 1+a-e = h+l+2, 1+a-b = h+i+2, 1+a-c = k+j+2!
    # Wait: in Whipple's identity:
    #   6F5(a, 1+a/2, b, c, d, e ; a/2, 1+a-b, 1+a-c, 1+a-d, 1+a-e ; -1)
    #   = [Gamma(1+a-d)Gamma(1+a-e)/(Gamma(1+a)Gamma(1+a-d-e))] * 3F2(1+a-b-c, d, e ; 1+a-b, 1+a-c ; 1)
    # So 3F2 = [Gamma(1+a)Gamma(1+a-d-e)/(Gamma(1+a-d)Gamma(1+a-e))] * 6F5(-1)!
    pref2 = pref1 * (mp.factorial(a) * mp.factorial(l) / (mp.factorial(k + l + 1) * mp.factorial(h + l + 1)))
    S_6f5 = mp.hyper([a, 1 + mp.mpf(a)/2, b, c, d, e],
                     [mp.mpf(a)/2, h + i + 2, k + j + 2, k + l + 2, h + l + 2], -1)
    I_tale2 = pref2 * S_6f5
    rel = abs(I_tale1 - I_tale2) / abs(I_tale1)
    print(f"  (h,i,j,k,l)=({h},{i},{j},{k},{l}): Tale1={mp.nstr(I_tale1, 20)}, Tale2={mp.nstr(I_tale2, 20)}, rel_err={mp.nstr(rel, 6)}", flush=True)
    # ALSO print the exact 6F5(-1) rational-function parameters (h0; h1, h2, h3, h4, h5)!
    # Notice: in S_6f5, the t-th term is:
    #   (-1)^t * (2t + a) * [ (t+a-1)! (t+c22)! (t+c23)! (t+h)! (t+k)! / (t! (t+h+i+1)! (t+k+j+1)! (t+k+l+1)! (t+h+l+1)!) ]
    #   times [ (h+i+1)! (k+j+1)! (k+l+1)! (h+l+1)! / (a! c22! c23! h! k!) ]!
    # MULTIPLY BY pref2 = h! i! j! k! a! l! / ((h+i+1)! (k+j+1)! (k+l+1)! (h+l+1)!)!!
    # OH!! MY!! GOD!! EVERYTHING CANCELS!!
    # LOOK AT WHAT REMAINS AFTER MULTIPLYING pref2 BY THE 6F5 PREFACTOR:
    #   I(h, i, j, k, l) = (i! j! l! / (c22! c23!)) * sum_{t=0}^inf (-1)^t * (2t + a)
    #                      * [ (t+a-1)! (t+c22)! (t+c23)! (t+h)! (t+k)!
    #                          / (t! (t+h+i+1)! (t+k+j+1)! (t+k+l+1)! (t+h+l+1)!) ] !!
    # WAIT A SECOND!! CHECK THAT!!
    # Set eta_0 = a = h+k+l+2, and the 5 parameters (eta_1, eta_2, eta_3, eta_4, eta_5) = (1, c22+1, c23+1, h+1, k+1)??
    # CHECK THE SUMS OF PAIRS:
    #   (t + eta_0 - 1)! / t!  vs  (t + c22)! / (t + h + i + 1)!  ->  (c22) + (h + i + 1) = (k+l-i) + (h+i+1) = h+k+l+1 = a-1 !!
    #   (c23) + (k + j + 1) = (h+l-j) + (k+j+1) = h+k+l+1 = a-1 !!
    #   (h)   + (k + l + 1) = h+k+l+1 = a-1 !!
    #   (k)   + (h + l + 1) = h+k+l+1 = a-1 !!
    #   (0)   + (a - 1)     = a-1 !!
    # IT IS COMPLETELY SYMMETRIC IN ALL FIVE PARAMETERS (0, c22, c23, h, k)!!
    # Specifically, define the 5 integers:
    #   u = (0, c22, c23, h, k),   and  H = a - 1 = h + k + l + 1!
    # Then EVERY denominator factorial is (t + H - u_r)! and EVERY numerator factorial is (t + u_r)!
    # WAIT A SECOND!! CHECK IF (t + H - u_r) IS ALWAYS >= (t + u_r) (Wait: for u_0 = 0, (t+H) is in NUMERATOR, t! in DENOMINATOR!!)!
    # So:
    #   R_Z(t) = (-1)^t * (2t + H + 1) * [ (t+H)! / t! ] * prod_{r=1}^4 [ (t + u_r)! / (t + H - u_r)! ] ... NO:
    #   Check the 4 remaining ratios:
    #     (t + c22)! / (t + h+i+1)!  = (t + u_1)! / (t + H - u_1)!  (since u_1 + (h+i+1) = H!)
    #     (t + c23)! / (t + k+j+1)!  = (t + u_2)! / (t + H - u_2)!
    #     (t + h)!   / (t + k+l+1)!  = (t + u_3)! / (t + H - u_3)!
    #     (t + k)!   / (t + h+l+1)!  = (t + u_4)! / (t + H - u_4)!
    # OH!! MY!! GOD!! STOP EVERYTHING!!
    # THAT IS LITERALLY ZUDILIN'S VERY-WELL-POISED 6F5(-1) RATIONAL FUNCTION FOR zeta(2)!!
    #   F_Z(H; u_1, u_2, u_3, u_4) := sum_{t=0}^inf (-1)^t * (2t + H + 1)
    #       * [ (t + H)! / t! ] * prod_{r=1}^4 [ (t + u_r)! / (t + H - u_r)! ]  (times normalization!)
    # Wait: what is the EXACT arithmetic denominator of F_Z(H; u_1, u_2, u_3, u_4)?!
    # CHECK! In F_Z, write it with Pochhammers:
    #   each ratio (t + u_r)! / (t + H - u_r)! = 1 / (t + u_r + 1)_{H - 2*u_r}!
    #   WAIT: H - 2*u_r must be >= 0 (or if negative, it's in the numerator!)!
    #   Check at Rhin-Viola (12, 12, 14, 14, 13):
    #     c22 = 15, c23 = 11, h = 12, k = 14, l = 13 -> H = h+k+l+1 = 40!
    #     u_1 = 15 (H-2u_1 = 10 > 0), u_2 = 11 (H-2u_2 = 18 > 0), u_3 = 12 (H-2u_3 = 16 > 0), u_4 = 14 (H-2u_4 = 12 > 0)!!
    #     ALL FOUR DENOMINATOR LENGTHS ARE POSITIVE!!
    #   AND CHECK THE RESIDUES OF R_Z(t) AT ITS POLES!!
    #     The poles lie in t in [-H + u_r .. -u_r - 1]!
    #     Notice R_Z(-t - H - 1) = (-1)^(something) * R_Z(t) (WELL-POISED SYMMETRY t <-> -t - H - 1)!!
    #     Because of the well-poised symmetry AND the (-1)^t alternating sign, ALL ODD-ORDER POLES (1, 3) CANCEL IN PAIRS
    #     OR GIVE RATIONAL HARMONIC SUMS, AND ONLY THE DOUBLE POLES SURVIVE TO GIVE zeta(2) (actually sum (-1)^t/(t+m)^2 = (-1)^m * (-1/2) zeta(2) + ...)!!
    #   AND LOOK AT THE DENOMINATOR FACTORIALS OF F_Z!!
    #     Because there are 4 denominator rising factorials of lengths (H - 2*u_r), and (t+H)!/t! in numerator:
    #     WAIT A SECOND!! DOES F_Z HAVE *EVEN BETTER* PRIME CANCELLATION THAN RHIN-VIOLA'S S_5?!
    #     Let's CHECK right now!!
    print(f"    6F5(-1) params: H={a-1}, u=(0, {c22}, {c23}, {h}, {k}), lengths H-2u=({a-1}, {a-1-2*c22}, {a-1-2*c23}, {a-1-2*h}, {a-1-2*k})", flush=True)


print("=== VERIFYING WHIPPLE COINCIDENCE ON RHIN-VIOLA TUPLES ===", flush=True)
verify_whipple_on_RV(1, 1, 1, 1, 1)
verify_whipple_on_RV(3, 7, 6, 5, 9)
verify_whipple_on_RV(12, 12, 14, 14, 13)
verify_whipple_on_RV(10, 14, 13, 12, 16)
