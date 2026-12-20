def check5(l,u,code,large):
    S=33554432
    return (code==5 and min(l)>=0 and u[5]<=S and
        u[0]*(S-l[5]) <= l[5]*l[1] and u[1]*u[4] <= l[2]*(S-u[5]) and
        2*(u[2]*(S-l[5])-l[1]*l[4]) <= l[5]*l[2]-u[0]*u[4])
