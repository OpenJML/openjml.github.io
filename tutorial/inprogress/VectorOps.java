// openjml --esc VectorOps.java
public class VectorOps {
    public static final double epsilon = 0.1e-9;


    //@ requires a.length == b.length;
    //@ requires (\forall int i; 0 <= i < a.length; !Double.isNaN(a[i]) && !Double.isNaN(b[i]));
    //@ requires (\forall int i; 0 <= i < a.length; Double.isFinite(a[i]) && Double.isFinite(b[i]));
    //@ requires Double.MIN_VALUE <= (\sum int i; 0 <= i < a.length; a[i]*b[i]) <= Double.MAX_VALUE;
    //@ ensures Math.abs(\result - (\sum int i; 0 <= i < a.length; a[i]*b[i])) < epsilon;
    //@ spec_pure
    public static double dotProduct(double [] a, double [] b) {
        double res = 0.0;
        //@ maintaining 0 <= i <= a.length;
        //@ maintaining Math.abs(res - (\sum int j; 0 <= j < i; a[i]*b[i])) < epsilon;
        //@ maintaining Double.MIN_VALUE <= res <= Double.MAX_VALUE;
        //@ decreasing a.length - i;
        for (int i = 0; i < a.length; i++) {
            res += a[i]*b[i];
        }
        return res;
    }
}
