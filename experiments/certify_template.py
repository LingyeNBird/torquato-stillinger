import pickle, mpmath as mp
mp.mp.dps = 300
Xs, L3s, C = pickle.load(open("hp_3.pkl", "rb"))
X = [[mp.mpf(v) for v in x] for x in Xs]; L3 = [mp.mpf(v) for v in L3s]
s3 = mp.sqrt(3); c, s = mp.mpf(13) / 14, 3 * s3 / 14
Ra1 = [c, s]; Ra2 = [c / 2 - s * s3 / 2, s / 2 + c * s3 / 2]
h = mp.sqrt(mp.mpf(2) / 3)
det = Ra1[0] * Ra2[1] - Ra1[1] * Ra2[0]
worst = 0; tmpl = {}
for k in range(21, 42):
    d = [X[k][a] - X[21][a] for a in range(3)]
    u = (d[0] * Ra2[1] - d[1] * Ra2[0]) / det; v = (Ra1[0] * d[1] - Ra1[1] * d[0]) / det
    U, V, Z = mp.nint(3 * u) / 3, mp.nint(3 * v) / 3, mp.nint(d[2] / h)
    err = max(abs(u - U), abs(v - V), abs(d[2] / h - Z)); worst = max(worst, err)
    tmpl[k] = (int(mp.nint(3 * u)), int(mp.nint(3 * v)), int(Z))
print("G2 deviation from exact rotated-FCC template:", mp.nstr(worst, 5))
print("template (3u,3v,layer):", tmpl)
g2int = [cc for cc in C if cc[0] >= 21 and cc[1] >= 21]
print("contacts total", len(C), "internal G2", len(g2int), "remaining", len(C) - len(g2int))
pickle.dump(tmpl, open("g2_template.pkl", "wb"))
