// openjml --esc Average.java
public class Average {

    /*@ requires !Double.isNaN(x) && Double.isFinite(x);
      @ requires !Double.isNaN(y) && Double.isFinite(y);
      @ requires Double.MIN_VALUE <= x+y <= Double.MAX_VALUE;
      @ ensures Math.abs(\result - (x+y)/2.0) < 0.001; @*/
    public double average(double x, double y) {
        return (x+y)/2.0;
    }
}
