\\ Independent recomputation of the records of OEIS A166944 (the sequence A166945) in PARI/GP.
\\ Between two indices with difference > 1 the value is a(n-1) = n + u with u fixed, so the next
\\ such index is fixed by the prime factors of u and u+2.  isprime() is a proof of primality.
\\ Usage: gp -q -s 2g verify.gp   (writes records.txt; stop with K below)
K = 137;
nextjump(n0, a0) = {
  my(u = a0 - n0 - 1, v = u + 2, best = 0, n, m, f, p, q, g, ap);
  if(u == 0, error("u = 0"));
  f = factor(abs(u))[,1];
  for(i = 1, #f, p = f[i];
    if(p == 2, n = if((n0+1) % 2 == 0, n0+1, n0+2), n = (n0 \ (2*p) + 1) * 2 * p);
    if(best == 0 || n < best, best = n));
  f = factor(abs(v))[,1];
  for(i = 1, #f, q = f[i];
    if(q == 2, next);
    m = (n0 - 2) \ q + 1; if((m*q) % 2 == 0, m++);
    n = m*q + 2; if(n <= n0, n += 2*q);
    if(best == 0 || n < best, best = n));
  n = best; ap = a0 + (n - 1 - n0);
  g = if(n % 2 == 0, gcd(n, ap), gcd(n - 2, ap));
  if(g <= 1, error("no jump"));
  [n, g, ap + g]
}
{
  my(n = 2, a = 4, rec = 2, k = 1, jumps = 1, r, g);
  \\ a(1) = 2, a(2) = 4: the first record is the difference 2 at n = 2
  write("records.txt", "1 2 2 1 0 0 0");
  while(k < K,
    r = nextjump(n, a); n = r[1]; g = r[2]; a = r[3]; jumps++;
    if(g > rec, rec = g; k++;
      write("records.txt", k, " ", g, " ", n, " ", isprime(g), " ", isprime(g-2), " ", n == g+2, " ", a == 3*g)));
  print("done: ", k, " records, ", jumps, " jumps");
}
quit
